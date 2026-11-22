"""Reuss-shear crossings, sharp gap orders and finite shear bounds on an axial stiffness ray."""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from axial_shear import minimum_test
from hill_shear_slices import D, J, ROOT2, TRACE, anisotropy, axial_hill_roots, traces
from opposite_hill import invariants
from weak_dimension import compact_interval


E = TRACE / sp.sqrt(3)
V = sp.Matrix([-1, -1, 2, 0, 0, 0]) / sp.sqrt(6)
MIX = sp.diag(0, 0, 0, 1, 1, 0)
PLANE = D - V*V.T - MIX
F0 = sp.diag(sp.Matrix([[1, 1, 1], [1, 1, 1], [1, 1, -8]]), 3, 3, 0)
HARM = sp.diag(sp.Matrix([[3, 1, -4], [1, 3, -4], [-4, -4, 8]]), -8, -8, 2)/35


def rational(value):
    return sp.Rational(Fraction(value))


def allowed(ray, z):
    a, b, h, d0, d1, d2 = ray
    return min(b+d1*z, b+d2*z, a*(b+d0*z)-2*h*h*z*z) > 0


def at_contrast(ray, z):
    a, b, h, d0, d1, d2 = ray
    if not allowed(ray, z):
        raise ValueError("contrast is outside the positive-definite interval")
    c = a*J + b*D + z*(ROOT2*h*(E*V.T+V*E.T) + d0*V*V.T + d1*MIX + d2*PLANE)
    s = c.inv()
    ah, bs, g = anisotropy(s)
    hill = 1/(2*bs)
    coupling, non_cauchy = traces(g)
    r = non_cauchy[2]/2
    harmonic_amplitude = -sp.trace(g*HARM)/(15*sp.trace(HARM*HARM))
    eigenvalues = list(s.eigenvals())
    low, high = sp.Min(*eigenvalues), sp.Max(*eigenvalues)
    residual = sp.trace((g-r*F0)**2)

    # Bounds on the deficit of the optimal shear compliance in (12) and (118).
    deficit = sp.S.Zero
    if not g.is_zero_matrix:
        qr = invariants(g)[1]
        deficit = qr**2/(48*16**2*high*sp.trace(g*g))
    if r != 0 and -4 <= coupling[2]/non_cauchy[2] <= -2 and r*harmonic_amplitude >= 0:
        deficit = sp.Max(deficit, residual/(12*240**2*high))
    lower = 1/(2*(bs-deficit/5))

    matrix = np.array([[Fraction(v) for v in row] for row in c.tolist()], dtype=object)
    pair, polynomials, translation = minimum_test(matrix)
    shear_low, upper = map(sp.Rational, pair[1])
    # The upper comparison in (118) works with the equality texture throughout
    # parameter space. Only its lower comparison requires the specified sector.
    denominator = bs-residual/(5*low)
    if denominator > 0:
        upper = sp.Min(upper, 1/(2*denominator))
    out = {"hill_minimum_shear": str(hill), "axial_attaining_pair_root_boxes": pair}
    if translation is not None:
        out["translation_free_coefficients"] = list(map(str, translation))
        lower = sp.Max(lower, shear_low)
    if residual == 0 or translation is not None:
        out["exact_minimum_shear_positive_root_descending"] = polynomials[1]
        out["accompanying_bulk_positive_root_descending"] = polynomials[0]
    if residual == 0:
        out["sharp_minimum_shear_outer_interval"] = [str(hill)]*2
        out["sharp_gap_outer_interval"] = ["0", "0"]
        root, _, _, _ = axial_hill_roots(ah, bs, r, False)
        out["unique_bulk_at_reuss_shear"] = str(sp.simplify(1/(3*root)))
    else:
        out["sharp_minimum_shear_outer_interval"] = compact_interval(lower, upper, False)
        out["sharp_gap_outer_interval"] = compact_interval(lower-hill, upper-hill, False)
    return out


def crossing_coefficient(ray, z, u_slope, v_slope):
    a, b, h, d0, d1, d2 = ray
    t0, t1, t2 = (b+d*z for d in (d0, d1, d2))
    det = a*t0-2*h*h*z*z
    x = z*u_slope/(det*t2)
    y = z*(t2*v_slope-(d2-d1)*z*u_slope)/(det*t1*t2)
    ell = (2*t0+a+4*h*z)/(3*det)
    bs = (a/det+2/t1+2/t2)/5
    return ((4*x-2*y)**2/(3*ell)+2*t2*(x+2*y)**2)/(250*bs**2)


def evaluate(problem):
    ray = tuple(map(rational, problem["axial_ray"]))
    a, b, h, d0, d1, d2 = ray
    if min(a, b) <= 0 or h == 0 or d0+2*d1+2*d2 != 0:
        raise ValueError("expected positive a,b, nonzero h, and d0+2*d1+2*d2=0")
    u = (a*(d2-d0)+2*h*b, 2*h*(h+d2))
    v = (a*(d2-d1)-h*b, h*(2*d2-3*d1))
    line = next((row for row in (u, v) if row[1] != 0), None)
    root = None if line is None else -line[0]/line[1]
    hit = (root is not None and root != 0 and all(c+m*root == 0 for c, m in (u, v))
           and allowed(ray, root))
    tangent = u[0] == v[0] == 0
    result = {"affine_U_and_V_constant_first": [list(map(str, row)) for row in (u, v)],
              "nonzero_attaining_contrasts": [str(root)] if hit else [],
              "sharp_gap_power_at_zero": 4 if tangent else 2}
    if tangent:
        coefficient = 2*h**4*(18*a**3-8*a*a*b+51*a*b*b+36*b**3)/(125*a**4*b*(a+2*b))
        result["quartic_gap_coefficient_at_zero"] = str(coefficient)
    if hit:
        result["sharp_gap_power_at_nonzero_crossing"] = 2
        result["quadratic_gap_coefficient_at_crossing"] = str(crossing_coefficient(ray, root, u[1], v[1]))
        result["at_crossing"] = at_contrast(ray, root)
    if "contrast" in problem:
        contrast = rational(problem["contrast"])
        result["at_requested_contrast"] = (result["at_crossing"] if hit and contrast == root
                                           else at_contrast(ray, contrast))
    return result


def check_example():
    tangent = evaluate({"axial_ray": [1, 1, 1, 2, -1, 0], "contrast": "1/5"})
    crossing = evaluate({"axial_ray": ["140/131", "15866/15065", "30/131", "7134/15065",
                                       "-2766/15065", "-801/15065"], "contrast": "99/100"})
    if (tangent["sharp_gap_power_at_zero"] != 4 or tangent["nonzero_attaining_contrasts"]
            or tangent["quartic_gap_coefficient_at_zero"] != "194/375"):
        raise ArithmeticError("tangent ray classification failed")
    finite = tangent["at_requested_contrast"]
    for key, expected in (("exact_minimum_shear_positive_root_descending", [1350, -90, -263]),
                          ("accompanying_bulk_positive_root_descending", [75, 45, -22])):
        coefficients = list(map(Fraction, finite[key]))
        if any(c*expected[0] != coefficients[0]*e for c, e in zip(coefficients, expected)):
            raise ArithmeticError("finite-contrast polynomial failed")
    if (crossing["nonzero_attaining_contrasts"] != ["1"] or crossing["sharp_gap_power_at_zero"] != 2
            or crossing["at_crossing"]["sharp_minimum_shear_outer_interval"] != ["1/2", "1/2"]
            or crossing["quadratic_gap_coefficient_at_crossing"] != "462110581413/1560310296875000"):
        raise ArithmeticError("isolated crossing failed")
    for row in (tangent, crossing):
        finite = row["at_requested_contrast"]
        lo, hi = map(Fraction, finite["sharp_gap_outer_interval"])
        if not 0 < lo <= hi or "translation_free_coefficients" not in finite:
            raise ArithmeticError("finite translation certificate failed")
    return {"tangent": tangent, "crossing": crossing}


if __name__ == "__main__":
    try:
        result = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
