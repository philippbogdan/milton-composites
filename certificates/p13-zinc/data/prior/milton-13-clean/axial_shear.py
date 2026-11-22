"""Test the axial shear endpoint certificates of AXIAL_SHEAR.md with rational arithmetic."""

import json
import math
import sys
from fractions import Fraction

import numpy as np

from energy_bounds import (
    DEVIATORIC_WORDS, METRIC, RAW, doubled_forms, integer_matrix, inverse,
    positive_integer, product_fields,
)


W = np.diag(METRIC).astype(object)
STRAIN_FREE = [Fraction(5, 26), Fraction(-1, 19), Fraction(-8, 15)]
STRESS_FREE = [Fraction(-7, 9), Fraction(-8, 11), Fraction(-2, 9)]


def root_interval(z, ell, q):
    """Enclose the positive root of z + ell*t - q*t**2, exactly if rational."""
    disc = ell**2 + 4*q*z
    a, b = math.isqrt(disc.numerator), math.isqrt(disc.denominator)
    if a*a == disc.numerator and b*b == disc.denominator:
        root = (ell + Fraction(a, b)) / (2*q)
        return root, root
    grid = 2**100
    lo = math.isqrt(disc.numerator * grid**2 // disc.denominator)
    return (ell + Fraction(lo, grid)) / (2*q), (ell + Fraction(lo + 1, grid)) / (2*q)


def positive_on_complement(center, radius, null_center, null_radius, metric=None):
    # A known null vector eliminates one coordinate. The remaining principal
    # submatrix must be positive definite for every coefficient in the enclosure.
    support = np.flatnonzero(np.abs(null_center) > null_radius)
    if not len(support):
        return False
    keep = np.delete(np.arange(len(center)), support[0])
    block = np.ix_(keep, keep)
    lower = center[block] - np.diag(np.sum(radius[block], axis=1))
    if not positive_integer(integer_matrix(lower)[0]):
        return False
    if metric is None:
        return True
    # Subtract a multiple of the physical Gram matrix on this representative
    # of the quotient. Its norm dominates distance to the exact null line.
    gap = Fraction(1, 16)
    while not positive_integer(integer_matrix(lower-gap*metric[block])[0]):
        gap /= 2
    return gap


def verify_translation(material, gram, dev_map, x0, x1, interval, free, wave_rows, gaps=None):
    dev = np.array([RAW[0] - RAW[2], RAW[1] - RAW[2], *RAW[3:]])
    forms = doubled_forms(product_fields(RAW, dev), DEVIATORIC_WORDS).astype(object) * Fraction(1, 2)
    local = np.kron(material, gram)
    left, right = interval
    mid, width = (left + right)/2, (right - left)/2
    xm = (x0 + mid*x1).ravel()
    slope = x1.ravel()
    mean = dev_map.ravel()
    metric = np.kron(W, gram)
    if abs(mean @ metric @ xm) <= width*abs(mean @ metric @ slope):
        return False
    known = np.tensordot(free, forms[[3, 4, 6]], axes=1)
    basis = forms[[0, 1, 2, 5]]
    # Four independent components of a transversely isotropic map on shear loads.
    rows = [0, 1, 10, 17]
    m0 = (basis @ xm).T[rows]
    m1 = (basis @ slope).T[rows]
    try:
        preconditioner = inverse(m0)
    except ArithmeticError:
        return False
    solved = preconditioner @ ((local - known) @ xm)[rows]
    drift = width * max(np.sum(np.abs(preconditioner @ m1), axis=1))
    if drift >= 1:
        return False
    rhs_slope = ((local - known) @ slope)[rows] - m1 @ solved
    error = width * max(np.abs(preconditioner @ rhs_slope)) / (1 - drift)
    center = known + np.tensordot(solved, basis, axes=1)
    radius = error * np.sum(np.abs(basis), axis=0)
    wave = [5*i + j for i in wave_rows for j in range(5)]
    w = np.ix_(wave, wave)
    if width == 0 and (np.any((local - center) @ xm)
                       or np.any(center[w] @ (xm - mean)[wave])
                       or np.any(center @ mean != mid * (metric @ mean))):
        return False
    material_gap = positive_on_complement(local - center, radius, xm, width*np.abs(slope),
                                          metric if gaps is not None else None)
    if not material_gap:
        return False
    wave_gap = positive_on_complement(center[w], radius[w], (xm - mean)[wave],
                                      width*np.abs(slope[wave]), metric[w] if gaps is not None else None)
    if wave_gap and gaps is not None:
        gaps.update(material=material_gap, wave=wave_gap)
    return bool(wave_gap)


def axial_test(c, wave_rows, free, gaps=None):
    hydro = np.sum(c[:3, :3])/3
    material = c / hydro
    material[3:, 3:] *= 2
    # Columns are the five raw deviatoric basis tensors in the raw six-vector basis.
    h = np.eye(6, dtype=int)[:, [0, 1, 3, 4, 5]]
    h[2, :2] = -1
    gram = h.T @ W @ h * Fraction(1)
    dev_map = h @ inverse(gram)
    wave = np.eye(6, dtype=int)[:, wave_rows]
    gamma = wave @ inverse(wave.T @ material @ wave) @ wave.T
    x0 = dev_map - gamma @ material @ dev_map
    x1 = gamma @ W @ dev_map
    trace = np.array([1, 1, 1, 0, 0, 0])
    hydro_load = np.outer(trace, trace)*Fraction(1, 3)
    dev_load = dev_map @ h.T
    pair, polynomials, intervals = [], [], []
    for load, rank, divisor in ((hydro_load, 1, 3), (dev_load, 5, 2)):
        z = np.sum(load * (material - material @ gamma @ material))
        ell = 2*np.sum(load * (W @ gamma @ material)) - rank
        q = np.sum(load * (W @ gamma @ W))
        interval = root_interval(z, ell, q)
        intervals.append(interval)
        pair.append([str(v * hydro / divisor) for v in interval])
        # Undo the energy normalization and express the root divided by its load factor.
        polynomials.append([str(q*(divisor/hydro)**2), str(-ell*divisor/hydro), str(-z)])
    if len(free) != 3:
        raise ValueError("expected three normalized free coefficients")
    sharp = verify_translation(material, gram, dev_map, x0, x1, intervals[1], free, wave_rows, gaps)
    if sharp and gaps is not None:
        for name in gaps:
            gaps[name] *= hydro
    return pair, polynomials, bool(sharp)


def minimum_test(c, free=None, gaps=None):
    """Test the specified strain translation, or the defaults for (21) and (120)."""
    if free is None:
        candidates = [STRAIN_FREE]
        for epsilon in map(Fraction, ("1/4", "1/2", "3/4", "1/8", "1/16", "1/32", "1/64")):
            candidates.append([-epsilon/4, -epsilon/4, -epsilon])
    else:
        candidates = [free]
    for coefficients in candidates:
        pair, polynomials, sharp = axial_test(c, [2, 3, 4], coefficients, gaps)
        if sharp:
            return pair, polynomials, coefficients
    return pair, polynomials, None


def axially_symmetric(c):
    return (not np.any(c[:3, 3:]) and not np.any(c[3:, 3:] != np.diag(np.diag(c[3:, 3:])))
            and c[0, 0] == c[1, 1] and c[0, 2] == c[1, 2] and c[3, 3] == c[4, 4]
            and c[5, 5] == c[0, 0]-c[0, 1])


def evaluate(problem):
    c = np.array([[Fraction(v) for v in row] for row in problem["stiffness"]], dtype=object)
    if c.shape != (6, 6) or np.any(c != c.T) or not positive_integer(integer_matrix(c)[0]):
        raise ValueError("expected a symmetric positive-definite 6 by 6 Kelvin matrix")
    if not axially_symmetric(c):
        raise ValueError("expected transverse isotropy about the third coordinate axis")
    strain = (list(map(Fraction, problem["strain_free_coefficients"]))
              if "strain_free_coefficients" in problem else None)
    stress = [Fraction(v) for v in problem.get("stress_free_coefficients", STRESS_FREE)]
    strain_gaps, stress_gaps = {}, {}
    pair, polynomials, lower = minimum_test(c, strain, strain_gaps)
    _, _, upper = axial_test(inverse(c), [0, 1, 5], stress, stress_gaps)
    isotropic = c[2, 2] == c[0, 0] and c[0, 1] == c[0, 2] and c[3, 3] == c[5, 5]
    result = {"axial_bulk_interval": pair[0], "axial_shear_interval": pair[1],
              "bulk_polynomial": polynomials[0], "shear_polynomial": polynomials[1],
              "global_shear_minimum_certified": lower is not None or isotropic,
              "global_shear_maximum_certified": upper or isotropic}
    if isotropic:
        result["unique_bulk_at_global_shear_minimum"] = True
        result["unique_bulk_at_global_shear_maximum"] = True
    elif lower is not None or upper:
        import sympy as sp
        from axial_rigidity import extremal_section
        stiffness = sp.Matrix(c.tolist())
        for name, certified, complementary in (("minimum", lower is not None, False),
                                               ("maximum", upper, True)):
            if certified:
                section = extremal_section(stiffness, complementary, problem,
                                           stress_gaps if complementary else strain_gaps)
                result[name+"_shear_section"] = section
                if section["unique_bulk_certified"]:
                    result["unique_bulk_at_global_shear_"+name] = True
    return result


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            c = np.diag([Fraction(71, 84), Fraction(71, 84), 1,
                         Fraction(1, 2), Fraction(1, 2), Fraction(29, 42)])
            c[0, 1] = c[1, 0] = Fraction(13, 84)
            lower = evaluate({"stiffness": c})
            s = np.diag([Fraction(3, 4), Fraction(3, 4), 1,
                         Fraction(169, 200), Fraction(169, 200), Fraction(1, 2)])
            s[0, 1] = s[1, 0] = Fraction(1, 4)
            upper = evaluate({"stiffness": inverse(s)})
            c[0, 2] = c[2, 0] = c[1, 2] = c[2, 1] = Fraction(1, 500)
            coupled = evaluate({"stiffness": c})
            if (not lower["global_shear_minimum_certified"]
                    or lower["axial_shear_interval"] != ["9/28"]*2
                    or not coupled["global_shear_minimum_certified"]
                    or not upper["global_shear_maximum_certified"]
                    or upper["axial_shear_interval"] != ["5/7"]*2
                    or lower["axial_bulk_interval"] != upper["axial_bulk_interval"]
                    or lower["axial_bulk_interval"] != ["1/3"]*2):
                raise ArithmeticError("an axial certificate failed")
            output = {"minimum_example": lower, "maximum_example": upper,
                      "coupled_minimum_example": coupled}
        else:
            output = evaluate(json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(output, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or numerical failure: {error}")
