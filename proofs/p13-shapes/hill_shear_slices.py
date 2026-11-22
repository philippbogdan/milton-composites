"""Hill shear sections, axial equality tests and bounds near a joint Voigt corner.

Read a rational six-by-six Kelvin stiffness matrix under 'stiffness'.
An optional physical 'shear' evaluates the two near-equality trials. For (136)
an optional 'bulk' evaluates the enclosure on maximum shear following (142).
"""

import itertools
import json
import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from axis_texture import sqrt_interval
from energy_bounds import crystal_matrices
from translation_gap import eigenvalue_bracket


ROOT2 = sp.sqrt(2)
TRACE = sp.Matrix([1, 1, 1, 0, 0, 0])
J = TRACE*TRACE.T/3
D = sp.eye(6)-J
PAIRS = ((0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1))
VARIABLES = sp.symbols("x y z")
SQRT2_BOUNDS = sqrt_interval(Fraction(2))


def kelvin(matrix):
    return sp.Matrix([matrix[i, j]*(1 if i == j else ROOT2) for i, j in PAIRS])


def spatial(vector):
    matrix = sp.zeros(3)
    for value, (i, j) in zip(vector, PAIRS):
        matrix[i, j] = matrix[j, i] = value/(1 if i == j else ROOT2)
    return matrix


def anisotropy(material):
    a = TRACE.dot(material*TRACE)/3
    b = (D*material).trace()/5
    return a, b, material-a*J-b*D


def traces(contrast):
    h = [2*contrast[j, k]-contrast[3+i, 3+i] for i, (j, k) in enumerate(PAIRS[3:])]
    h += [ROOT2*contrast[3+j, 3+k]-2*contrast[i, 3+i] for i, (j, k) in enumerate(PAIRS[3:])]
    return contrast*TRACE, sp.Matrix(h)


def algebraic_bounds(value):
    """Outward rational endpoints for an element of Q(sqrt(2))."""
    value = sp.expand(sp.radsimp(value))
    coef = value.coeff(ROOT2)
    base = Fraction(value-coef*ROOT2)
    coeff = Fraction(coef)
    lo, hi = sorted(base+coeff*r for r in SQRT2_BOUNDS)
    return lo, hi


def abs_upper(value):
    return max(map(abs, algebraic_bounds(value)))


def norm_upper(squared):
    return sqrt_interval(max(Fraction(0), algebraic_bounds(squared)[1]))[1]


def spectral_upper(material):
    return max(sum(abs(v) for v in material.row(i)) for i in range(material.rows))


def best_coefficients(gram, drive):
    # The matrix is positive semidefinite, of size at most two. For rank one,
    # either nonzero diagonal supplies the whole trial space in the energy norm.
    if sp.expand(gram.det()) != 0:
        return (gram.inv()*drive).applyfunc(sp.radsimp)
    coeffs = sp.zeros(gram.rows, 1)
    for i in range(gram.rows):
        if gram[i, i] != 0:
            coeffs[i] = sp.radsimp(drive[i]/gram[i, i])
            break
    return coeffs


def trial_energy(material, hydro, marker, trials, variance, delta):
    """Use the best direction in the variance Gram matrix, then verify (73) or (74)."""
    vectors = sp.Matrix.hstack(*(x*marker+y*hydro for x, y, _ in trials))
    shifts = sp.Matrix([c for _, _, c in trials])
    energy = TRACE.dot(material*TRACE)
    drive = vectors.T*material*TRACE
    gram = (vectors.T*material*vectors+energy*variance*shifts*shifts.T).applyfunc(sp.expand)
    weights = best_coefficients(gram, drive)
    if not delta:
        return sp.radsimp(energy-drive.dot(weights))
    if weights.is_zero_matrix:
        return energy
    x = sum(v*t[0] for v, t in zip(weights, trials))
    y = sum(v*t[1] for v, t in zip(weights, trials))
    error = (2*abs_upper(x)+sqrt_interval(Fraction(3))[1]*abs_upper(y))*delta
    response = D*material*TRACE
    coef_lo, coef_hi = algebraic_bounds(drive.dot(weights))
    signal = max(Fraction(0), coef_lo, -coef_hi)-norm_upper(response.dot(response))*error
    norm = norm_upper(weights.dot(gram*weights))+norm_upper(spectral_upper(material))*error
    return energy-max(Fraction(0), signal)**2/norm**2 if norm else energy


def moment_enclosure(material, a, b, mass, first):
    """Enclose I:L_eff I using the mass and any determined first moment."""
    if mass == 0:
        return 3*a, 3*a
    relative = (J/a+D/b)*material
    numbers = np.array(relative.tolist(), dtype=object)
    numbers = np.array([[Fraction(v) for v in row] for row in numbers], dtype=object)
    low = max(eigenvalue_bracket(numbers, 0, 64)[0], 1/spectral_upper(relative.inv()))-1
    high = eigenvalue_bracket(numbers, 5, 64)[1]-1
    if first is None:
        return 3*a-mass/(1+low), 3*a-mass/(1+high)
    mean = sp.radsimp(first/mass)
    chord = (high-mean)/((high-low)*(1+low))+(mean-low)/((high-low)*(1+high))
    return sp.radsimp(3*a-mass*chord), sp.radsimp(3*a-mass/(1+mean))


def cubic_residual(contrast, h):
    """Integral in (78) by harmonic projection and exact spherical moments."""
    v = sp.Matrix(VARIABLES)
    vv = kelvin(v*v.T)
    f = sp.expand(vv.dot(contrast*vv))
    squared = v.dot(v)
    lap = sum(sp.diff(f, x, 2) for x in v)
    lap2 = sum(sp.diff(lap, x, 2) for x in v)
    harmonic = f-squared*lap/14+squared**2*lap2/280
    q = spatial(h)/3
    lifted = sp.Rational(6, 7)*squared*v.dot(q*v)-harmonic/15
    matrix = sp.hessian(sp.expand(lifted), VARIABLES)/12
    integrand = sp.Poly(matrix.det(), *VARIABLES, extension=ROOT2)
    total = sp.S.Zero
    for powers, coef in integrand.terms():
        if all(n % 2 == 0 for n in powers):
            total += coef*math.prod(sp.factorial2(n-1) for n in powers)/sp.factorial2(sum(powers)+1)
    return sp.simplify(total-sp.Rational(3, 125)*q.det())


def tensor_components(contrast):
    indices = {(i, j): k for k, pair in enumerate(PAIRS) for i, j in (pair, pair[::-1])}
    components = {}
    for row in itertools.product(range(3), repeat=4):
        i, j, k, l = row
        components[row] = contrast[indices[i, j], indices[k, l]] / (
            (1 if i == j else ROOT2)*(1 if k == l else ROOT2))
    return components


def fully_symmetric_part(contrast):
    values = tensor_components(contrast)
    return sp.Matrix([[(1 if i==j else ROOT2)*(1 if k==l else ROOT2)*
                       (values[i,j,k,l]+values[i,k,j,l]+values[i,l,j,k])/3
                       for k,l in PAIRS] for i,j in PAIRS]).applyfunc(sp.expand)


def alternating_cubic(contrast):
    perms = list(itertools.permutations(range(3)))
    signs = {p: int(sp.LeviCivita(*p)) for p in perms}
    components = tensor_components(contrast)
    value = 0
    for rows in itertools.product(perms, repeat=4):
        u, v, w = zip(*rows)
        value += math.prod(signs[row] for row in rows)*components[u]*components[v]*components[w]
    return sp.simplify(value)


def axial_hill_roots(a, b, r, voigt):
    """Axial drift roots and the contact exponent in (122), (123) and (128)."""
    c = 1 if voigt else 2
    acoustic = a+2*b+3*r if voigt else 2*a+b+6*r
    rate = sp.sqrt((acoustic-12*c*r)/acoustic)
    center = a+3*r-acoustic/(2*c)
    radius = acoustic*rate/(2*c)
    omega = ((2 if voigt else 1)/acoustic+2/b)/5
    return tuple(map(sp.simplify, (center+radius, center-radius, b-1/omega, 1/rate)))


def axial_depth_test(stiffness, compliance, n, depth):
    """Uniform gap (138) for a given positive number of laminate levels."""
    _, _, f = anisotropy(stiffness)
    _, h = traces(f)
    norm2 = sp.trace(f*f)
    if h.is_zero_matrix:
        plane = TRACE-n
        gamma = sp.simplify(3*n.dot(f*plane)-3*plane.dot(f*plane)/4)
        if gamma == 0:
            return {"depth": depth, "voigt_shear_attainable": depth >= 4,
                    "reuss_shear_attainable": False}
        k2 = 6912*norm2/(7*gamma**2)
    else:
        amplitude2 = 3*h.dot(h)/2
        k2 = 3072*norm2/amplitude2
    k = sp.ceiling(sp.sqrt(k2))
    upper = spectral_upper(stiffness)
    ell = 1+sp.ceiling(sp.sqrt(upper*spectral_upper(compliance)))
    growth = (1+ell*(k+1))**2
    first_gap = norm2/(10*upper*(ell*k)**2)
    lower = str(first_gap) if depth == 1 else f"{first_gap*(growth-1)}/({growth}**{depth} - 1)"
    return {"depth": depth, "voigt_shear_attainable": False, "reuss_shear_attainable": False,
            "secant_constant_upper": str(k), "physical_voigt_shear_gap_lower": lower}


def axial_reuss(material, a, b, contrast, hydro, stiffness=None, depth=None):
    """Use a rotation-covariant spatial matrix to recover a possible material axis."""
    varying_bulk = not hydro.is_zero_matrix
    if contrast.is_zero_matrix:
        out = {"varying_bulk": False, "isotropic": True, "transversely_isotropic": True,
               "voigt_shear_attainable_at_bounded_laminate_depth": True,
               "reuss_shear_attainable_at_bounded_laminate_depth": True}
        if depth is not None:
            out["at_laminate_depth"] = {"depth": depth, "voigt_shear_attainable": True, "reuss_shear_attainable": True}
        return out
    nonaxial = {"varying_bulk": varying_bulk, "transversely_isotropic": False}
    matrix = spatial(hydro)
    if not varying_bulk:
        matrix = spatial(traces(contrast)[1])
        if matrix.is_zero_matrix:
            square = sum((spatial(contrast.col(i))**2 for i in range(6)), sp.zeros(3))
            matrix = (square-sp.trace(square)*sp.eye(3)/3).applyfunc(sp.simplify)
    if matrix.is_zero_matrix:
        return nonaxial
    amplitude = sp.radsimp(3*(matrix**3).trace()/(matrix**2).trace())
    if not amplitude:
        return nonaxial
    axis = (sp.eye(3)/3+matrix/amplitude).applyfunc(sp.radsimp)
    if not (axis*axis-axis).applyfunc(sp.simplify).is_zero_matrix:
        return nonaxial
    director = next(axis.col(i) for i in range(3) if not axis.col(i).is_zero_matrix)
    x, y, z = director
    spin = sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    basis = [spatial(sp.eye(6).col(i)) for i in range(6)]
    rot = sp.Matrix.hstack(*(kelvin(spin*e-e*spin) for e in basis))
    if not (rot*material-material*rot).applyfunc(sp.simplify).is_zero_matrix:
        return nonaxial
    out = {"varying_bulk": varying_bulk, "transversely_isotropic": True,
           "reuss_shear_attainable_at_bounded_laminate_depth": False}
    n = kelvin(axis)
    if stiffness is not None and depth is not None:
        out["at_laminate_depth"] = axial_depth_test(stiffness, material, n, depth)
    if not varying_bulk:
        out["voigt_shear_attainable_at_bounded_laminate_depth"] = False
        return out
    transverse = sp.eye(3)-axis
    mixed = sp.Matrix.hstack(*(kelvin(axis*e*transverse+transverse*e*axis) for e in basis))
    marker = TRACE*TRACE.T-9*n*n.T+3*mixed
    r = -amplitude/9
    allowed = bool((contrast-r*marker).applyfunc(sp.simplify).is_zero_matrix)
    out["reuss_shear_attainable"] = allowed
    if allowed:
        root, _, _, exponent = axial_hill_roots(a, b, r, False)
        bulk = str(sp.simplify(1/(3*root)))
        out.update({"r": str(r), "attained_bulk": bulk, "unique_bulk_at_reuss_shear": bulk,
                    "reuss_contact_exponent_upper_bound_on_gap": str(exponent),
                    "reuss_shear": str(1/(2*b))})
    if stiffness is not None:
        av, bv, f = anisotropy(stiffness)
        coupling, non_cauchy = traces(f)
        q = n-TRACE/3
        p0 = 3*q*q.T/2
        p2 = D-p0-mixed
        v0 = 3*(TRACE*q.T+q*TRACE.T)/2-3*p0/2+3*p2/4
        rv = sp.simplify(-non_cauchy.dot(q)/4)
        rho = sp.simplify(3*n.dot(coupling)/2)
        fourth_moment = n*n.T-J/3-2*D/15
        finite = bool((f-rho*fourth_moment).applyfunc(sp.simplify).is_zero_matrix)
        out["voigt_shear_attainable_at_bounded_laminate_depth"] = finite
        if finite:
            out.update({"voigt_shear_attainable": True, "unique_bulk_at_voigt_shear": str(av/3),
                        "minimum_laminate_depth_at_voigt_shear": 4,
                        "minimum_axis_lines_at_voigt_shear": 6,
                        "minimum_axis_lines_at_depth_four": 7,
                        "minimum_depth_with_six_axis_lines": 5})
        elif rv != 0 and (f-rv*v0).applyfunc(sp.simplify).is_zero_matrix:
            root, _, _, exponent = axial_hill_roots(av, bv, rv, True)
            out.update({"voigt_shear_attainable": True, "unique_bulk_at_voigt_shear": str(root/3),
                        "voigt_contact_exponent_upper_bound_on_gap": str(exponent)})
        elif sp.simplify(coupling.dot(non_cauchy)+3*non_cauchy.dot(non_cauchy)/4) != 0:
            out["voigt_shear_attainable"] = False
        elif rv != 0 and sp.simplify(sp.trace(f*f)-99*rv**2/8) <= 0:
            out["voigt_shear_attainable"] = False
    return out


def voigt_variance_deficit(norm_squared, hydro, h, upper):
    """Lower bound on ten times the physical shear gap in (130)."""
    mixed = hydro+3*h/4
    required = sp.expand(33*h.dot(h)/64+mixed.dot(mixed))
    if required <= norm_squared:
        return sp.S.Zero
    return (sp.sqrt(required)-sp.sqrt(norm_squared))**2/(192*upper)


def voigt_corner_envelope(c, s, bulk=None):
    """Bounds on the upper shear boundary when the joint Voigt corner is attained."""
    av, bv, _ = anisotropy(c)
    ar = 3/TRACE.dot(s*TRACE)
    br = 5/sp.trace(D*s)
    h = 1/(av+2*bv)
    d = sp.Rational(2, 5)*(1/bv+h)
    da, db = ar-av, br-bv
    slope_lo = 21/(110*spectral_upper(c)*spectral_upper(s))
    slope_hi = sp.Rational(3, 2)*(db/da)*(1+h*da)/(1+d*db)
    out = {"left_slope_interval": list(map(str, (slope_lo, slope_hi)))}
    if bulk is not None:
        k = sp.Rational(Fraction(bulk))
        if 3*k < ar or 3*k > av:
            out["at_prescribed_bulk"] = {"excluded_by": "Hill bulk interval"}
        else:
            x = 3*k-av
            fraction = x*(1+h*da)/(da*(1+h*x))
            lower = (bv+fraction*db/(1+(1-fraction)*d*db))/2
            upper = bv/2-slope_lo*(av/3-k)
            out["at_prescribed_bulk"] = {"bulk": str(k), "maximum_shear_interval": list(map(str, (lower, upper)))}
    return out


def face_test(c, s, voigt, shear=None):
    material = c if voigt else s
    a, b, f = anisotropy(material)
    hydro, h = traces(f)
    hh, bh = sp.expand(h.dot(h)), sp.expand(hydro.dot(h))
    ff = f.norm()**2
    reported_shear = (b/2 if voigt else 1/(2*b)) if shear is None else shear
    deficit = sp.expand(5*(b-(2*reported_shear if voigt else 1/(2*reported_shear))))
    out = {"shear": str(reported_shear)}
    if deficit < 0:
        return dict(out, excluded_by="Hill shear")
    delta = norm_upper(12*spectral_upper(material)*deficit)
    q = sp.expand(bh+3*hh/4 if voigt else ff-2*hydro.dot(hydro)-hh-4*bh/3)
    if not delta and q != 0:
        return dict(out, excluded_by="quadratic shear condition (12)")
    if not delta and not voigt and bh > 0:
        return dict(out, excluded_by="negative variance in (19)")
    if voigt:
        gap = voigt_variance_deficit(ff, hydro, h, spectral_upper(c))
        if gap:
            out["shear_trace_deficit_lower_130"] = str(gap)
            if deficit < gap:
                return dict(out, excluded_by="Voigt shear kernel variance (130)")
        variance = hh/24 if not delta else (norm_upper(hh)+2*delta)**2/24
    elif not delta:
        variance = -bh/18
    else:
        e = sqrt_interval(Fraction(3))[1]*delta
        variance = min(Fraction(ff)/90, (-algebraic_bounds(bh)[0]+e*norm_upper(hh)
                       +2*delta*(norm_upper(hydro.dot(hydro))+e))/18)
        if variance < 0:
            return dict(out, excluded_by="negative variance in (74)")
    strain = [(1, 0, -2)] if voigt else [(0, 1, -3)]
    stress = [(0, 1, -3), (1, 0, 4)] if voigt else [(1, 0, -2)]
    lower = sp.radsimp(1/trial_energy(s, hydro, h, stress, variance, delta))
    upper = sp.radsimp(trial_energy(c, hydro, h, strain, variance, delta)/9)
    if not delta:
        if voigt:
            mass = 9*hh/(8*(a+2*b))
            first = 9*h.dot(f*h)/(4*(a+2*b)**2)
        else:
            mass = -3*bh/(2*a+b)
            first = 9*h.dot(f*h)/(2*a+b)**2 if (hydro+3*h).is_zero_matrix else None
        mlo, mhi = moment_enclosure(material, a, b, mass, first)
        if voigt:
            lower, upper = max(lower, mlo/9), min(upper, mhi/9)
        else:
            if mhi <= 0:
                return dict(out, excluded_by="nonpositive complementary energy bound")
            lower = max(lower, 1/mhi)
            if mlo > 0:
                upper = min(upper, 1/mlo)
        out["resolvent_mass_and_first_moment"] = [
            str(sp.radsimp(mass)), str(sp.radsimp(first)) if first is not None else None]
    if lower > upper:
        return dict(out, excluded_by="incompatible bulk bounds")
    return dict(out, conditional_bulk_interval=[str(lower), str(upper)])


def evaluate(problem):
    c, s = [sp.Matrix(m.tolist()) for m in crystal_matrices(problem)]
    a, b, f = anisotropy(s)
    hydro, h = traces(f)
    depth = problem.get("laminate_depth")
    if depth is not None and (type(depth) is not int or depth < 1):
        raise ValueError("laminate_depth must be a positive integer")
    axial = axial_reuss(s, a, b, f, hydro, c, depth)
    reuss = face_test(c, s, False)
    voigt = face_test(c, s, True)
    result = {"axial_classification": axial, "voigt_shear": voigt, "reuss_shear": reuss}
    if axial["varying_bulk"] and axial.get("voigt_shear_attainable_at_bounded_laminate_depth"):
        result["joint_voigt_boundary"] = voigt_corner_envelope(c, s, problem.get("bulk"))
    gap = 0
    if not f.is_zero_matrix:
        if (hydro+3*h).applyfunc(sp.simplify).is_zero_matrix:
            value = cubic_residual(f, h)
            result["cubic_residual_78"] = str(value)
            if value != 0:
                gap = sp.radsimp(value**2/(12*10**20*spectral_upper(s)*f.norm()**4))
                result["reuss_shear_deficit_lower_79"] = str(gap)
                reuss.update(excluded_by="cubic determinant (78)")
        if h.is_zero_matrix:
            value = alternating_cubic(f)
            result["cubic_residual_80"] = str(value)
            if value != 0:
                reuss.update(excluded_by="alternating contraction (80)")
    if axial.get("reuss_shear_attainable") is False and "excluded_by" not in reuss:
        reuss["excluded_by"] = "transversely isotropic classification (75)"
    if axial.get("voigt_shear_attainable") is False and "excluded_by" not in voigt:
        voigt["excluded_by"] = "axial Voigt equality test following (130)"
    for name, row in (("voigt", voigt), ("reuss", reuss)):
        if "excluded_by" in row:
            row.pop("conditional_bulk_interval", None)
            row.pop("resolvent_mass_and_first_moment", None)
        elif (bulk := axial.get(f"unique_bulk_at_{name}_shear")) is not None:
            row["conditional_bulk_interval"] = [bulk, bulk]
            row["unique_bulk"] = bulk
    if "shear" in problem:
        m = sp.Rational(Fraction(problem["shear"]))
        if m <= 0:
            raise ValueError("shear must be positive")
        rows = [face_test(c, s, side, m) for side in (True, False)]
        if m == sp.Rational(voigt["shear"]):
            rows[0] = voigt
        if m == sp.Rational(reuss["shear"]):
            rows[1] = reuss
        elif gap and 5*(b-1/(2*m)) < gap:
            rows[1] = {"excluded_by": "cubic shear gap (79)"}
        excluded = next((row["excluded_by"] for row in rows if "excluded_by" in row), None)
        if excluded:
            result["at_prescribed_shear"] = {"excluded_by": excluded}
        else:
            iv = [[sp.sympify(x) for x in row["conditional_bulk_interval"]] for row in rows]
            lo, hi = max(x[0] for x in iv), min(x[1] for x in iv)
            result["at_prescribed_shear"] = ({"conditional_bulk_interval": [str(lo), str(hi)]} if lo <= hi
                                             else {"excluded_by": "disjoint trial intervals"})
    return result


def check_examples():
    unit = sp.eye(6)
    cyclic = unit.copy()
    cyclic[:3, :3] = sp.Matrix([[2, -1, 0], [-1, 1, 1], [0, 1, 3]])/2
    upper = evaluate({"stiffness": cyclic.tolist()})["voigt_shear"]
    if (upper.get("conditional_bulk_interval") != ["23/96", "11/42"]
            or upper["resolvent_mass_and_first_moment"] != ["3/4", "1/8"]):
        raise ArithmeticError("cyclic face enclosure failed")
    near = evaluate({"stiffness": cyclic.tolist(), "shear": "499999/1000000"})["at_prescribed_shear"]
    lo, hi = map(sp.Rational, near["conditional_bulk_interval"])
    if not sp.Rational("0.10729") < lo <= hi < sp.Rational("0.26934"):
        raise ArithmeticError("cyclic prescribed-shear enclosure failed")
    f0 = sp.diag(0, 0, 0, 3, 3, 0)
    f0[:3, :3] = sp.Matrix([[1, 1, 1], [1, 1, 1], [1, 1, -8]])
    fm = sp.diag(0, 0, 0, -27, -27, 12)
    fm[:3, :3] = sp.Matrix([[25, 13, -17], [13, 25, -17], [-17, -17, -8]])
    fm /= 7
    plus, minus = [evaluate({"stiffness": (unit+f/20).inv().tolist()}) for f in (f0, fm)]
    bulk = plus["axial_classification"].get("unique_bulk_at_reuss_shear")
    if (bulk is None or plus["reuss_shear"].get("conditional_bulk_interval") != [bulk, bulk]
            or plus["reuss_shear"]["resolvent_mass_and_first_moment"] != ["9/200", "-9/2000"]
            or not plus["axial_classification"].get("reuss_shear_attainable")
            or plus["cubic_residual_78"] != "0"
            or minus["axial_classification"].get("reuss_shear_attainable") is not False
            or sp.Rational(minus["cubic_residual_78"]) != sp.Rational(544, 300125*20**3)
            or minus["reuss_shear"].get("excluded_by") != "cubic determinant (78)"):
        raise ArithmeticError("axial cubic criterion failed")
    for r, s in ((1, 0), (0, 1)):
        f = ((r+s)*f0+(r-s)*fm)/2
        _, h = traces(f)
        expected = -sp.Rational(16, 300125)*(r-s)*(8*r*r+33*r*s+8*s*s)
        if cubic_residual(f, h) != expected:
            raise ArithmeticError("axial determinant polynomial failed")
    gap = sp.Rational(minus["reuss_shear_deficit_lower_79"])
    test_shear = 1/(2*(1-gap/10))
    ruled_out = evaluate({"stiffness": (unit+fm/20).inv().tolist(),
                          "shear": str(test_shear)})["at_prescribed_shear"]
    if ruled_out.get("excluded_by") != "cubic shear gap (79)":
        raise ArithmeticError("finite cubic shear gap failed")
    attained = sp.sympify(plus["axial_classification"]["attained_bulk"])
    if sp.simplify(attained-40/(3*(13+3*sp.sqrt(77)))) != 0:
        raise ArithmeticError("axial attaining bulk failed")
    if evaluate({"stiffness": (unit+f0/20).inv().tolist(),
                 "shear": "1/2"})["at_prescribed_shear"]["conditional_bulk_interval"] != [bulk, bulk]:
        raise ArithmeticError("prescribed Reuss shear missed its unique bulk")
    # Check the alternating contraction at four independent amplitude ratios
    # using fully symmetric axial tensors, which verifies this homogeneous cubic.
    n = sp.Matrix([0, 0, 1])
    q = n*n.T-sp.eye(3)/3
    for r, s in ((0, 1), (1, 0), (1, 1), (1, -1)):
        def tensor(i, j, k, l):
            ij, ik, il = int(i == j), int(i == k), int(i == l)
            jk, jl, kl = int(j == k), int(j == l), int(k == l)
            a0 = sp.Rational(ij*kl+ik*jl+il*jk, 15)
            a2 = (ij*q[k, l]+ik*q[j, l]+il*q[j, k]+jk*q[i, l]+jl*q[i, k]+kl*q[i, j])/7
            return (r-s)*a2+s*(int(i == j == k == l == 2)-a0)

        f = sp.Matrix([[tensor(i, j, k, l)*(1 if i == j else ROOT2)*(1 if k == l else ROOT2)
                        for k, l in PAIRS] for i, j in PAIRS])
        expect = sp.Rational(16, 25725)*(10*r-3*s)*(55*r*r+30*r*s-36*s*s)
        if alternating_cubic(f) != expect:
            raise ArithmeticError("axial alternating cubic failed")
    return {"cyclic_maximum_shear": upper, "axial_minimum_shear": plus["reuss_shear"],
            "attained_bulk": str(attained), "reflected_cubic_residual": minus["cubic_residual_78"],
            "reflected_shear_deficit_lower": minus["reuss_shear_deficit_lower_79"]}


if __name__ == "__main__":
    try:
        data = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(data, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
