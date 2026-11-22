"""Certified physical shear intervals from a rational 6 by 6 Kelvin stiffness.

Use bulk or fraction_from_voigt to choose the exact bulk, and shear to test a pair. Optional axis=x,y,z and
plane=mixed,transverse specify a comparison plane. The default selects among
the six coordinate planes and adds the unrestricted degree-two projection.
weak_scale controls the normalization of shear
deficits and accuracy is in those scaled units. Rational strings are accepted.
"""

import json
import math
import sys
from fractions import Fraction as Q
from functools import lru_cache

import sympy as sp

from axis_texture import sqrt_interval
from shear_plane import outward, support_bounds, wave_matrices, weak_section
from two_marker import wave_bounds


I = sp.Matrix([1, 1, 1, 0, 0, 0])
J = I*I.T/3
D = sp.eye(6)-J
ROOT = sp.sqrt(2)
ROOT_BOUNDS = sqrt_interval(Q(2))
EYES = [sp.eye(3)[:, i] for i in range(3)]


def spatial_shear(p, q):
    return (p*q.T+q*p.T)/ROOT


KELVIN = [p*p.T for p in EYES]+[spatial_shear(EYES[i], EYES[j]) for i, j in ((1, 2), (2, 0), (0, 1))]


def inner(a, b):
    return sum(x*y for x, y in zip(a, b))


@lru_cache(maxsize=6)
def plane_basis(axis, plane):
    k = "xyz".index(axis)
    p, r, n = EYES[(k+1) % 3], EYES[(k+2) % 3], EYES[k]
    space = ([spatial_shear(n, p), spatial_shear(n, r)] if plane == "mixed" else
             [(p*p.T-r*r.T)/ROOT, spatial_shear(p, r)])
    vectors, operators = [], []
    for v in space:
        vectors.append(sp.Matrix([inner(v, load) for load in KELVIN]))
        operators.append(D*sp.Matrix([[inner(row, v*col+col*v) for col in KELVIN] for row in KELVIN])*D)
    return vectors, operators


def upper_radical(value):
    """Upper enclosure for an exact number in Q(sqrt(2))."""
    value = sp.expand(value)
    radical = value.coeff(ROOT)
    rational = value-radical*ROOT
    return Q(rational)+Q(radical)*(ROOT_BOUNDS[1] if radical >= 0 else ROOT_BOUNDS[0])


def comparison_number(value):
    value = sp.expand(value)
    return Q(value) if value.is_Rational else Q(str(sp.N(value, 12)))


def unrestricted_markers(f, marker, a, b, x, h, norm_f, compliance, isotropic, step):
    """Project onto both degree-two parts in the actual material frame, (232)."""
    dev = D*f*D
    contraction = sum((dev[i, j]*(p*t+t*p) for i, p in enumerate(KELVIN)
                       for j, t in enumerate(KELVIN)), sp.zeros(3))
    v = (sp.Rational(3, 7)*(contraction-sp.trace(contraction)*sp.eye(3)/3)).applyfunc(sp.expand)
    v_sq = inner(v, v).expand()
    if marker is None:
        amplitude = sp.S.Zero
    else:
        direction = marker/sp.sqrt(inner(marker, marker))
        q = sum((k*p for k, p in zip(direction, KELVIN)), sp.zeros(3))
        amplitude = inner(direction, f*I)/3
    residual_sq = (inner(f, f)-6*amplitude**2-7*v_sq/3).expand()
    residual = sqrt_interval(max(Q(0), upper_radical(residual_sq)))[1]
    dev_sq = upper_radical(2*v_sq/3)
    model_norm = (sqrt_interval(dev_sq)[1]+sqrt_interval(dev_sq+12*Q(amplitude**2))[1])/2
    norm_f = min(norm_f, model_norm+residual)
    floor, ceiling = min(a, b), max(a, b)
    relative = h*norm_f/floor
    lower = max(1-relative, Q(1/inner(compliance, isotropic)))
    upper = min(1+relative, Q(6))
    kappa = ceiling*upper/(floor*lower)
    factor = max(1/lower-1, 1-1/upper)
    if marker is not None and x not in (0, 1):
        factor += kappa**2*(1-lower**2/upper)/lower
    error = (norm_f**2*factor+residual*(norm_f+model_norm))/floor
    if marker is None:
        _, rows = wave_matrices(a, b, 0, (0, 1))
        values = [row[1]*v_sq for row in rows]
        bounds = (min(values), min(values), max(values), max(values))
    else:
        _, bounds, _, _, _, _ = wave_bounds(sp.Rational(a), sp.Rational(b), amplitude,
                                             q, v, sp.Rational(x))
    yl, il, ih, yh = bounds
    outer = [max(Q(0), step*int(sp.floor((yl-error)/step))), step*int(sp.ceiling((yh+error)/step))]
    inside = [step*int(sp.ceiling((il+error)/step)), step*int(sp.floor((ih-error)/step))]
    return outer, inside, {"jordan_marker": [[str(z) for z in row] for row in v.tolist()],
                           "coupling_amplitude": str(amplitude), "residual_norm_upper": str(residual),
                           "scaled_comparison_error_upper": outward((error, error), step)[1]}


def fit_plane(perturbation, marker, axis, plane, floor, source_norm):
    basis, jordan = plane_basis(axis, plane)
    # Only the choice of a trial direction uses a floating approximation.
    # All errors for the selected rational rotation are certified below.
    if marker is None:
        c, s = Q(1), Q(0)
    else:
        normalized = marker/max(map(abs, marker))
        x, y = [float(inner(v, normalized)) for v in basis]
        if x < 0:
            x, y = -x, -y
        t = Q(str(round(y/(math.hypot(x, y)+x), 10))) if x or y else Q(0)
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    q = c*basis[0]+s*basis[1]
    jq, jw = c*jordan[0]+s*jordan[1], -s*jordan[0]+c*jordan[1]
    amplitude = comparison_number(inner(q, perturbation*I)/3)
    v = tuple(comparison_number(sp.Rational(3, 7)*inner(op, perturbation)) for op in (jq, jw))
    model = amplitude*(I*q.T+q*I.T)+v[0]*jq+v[1]*jw
    difference = perturbation-model
    residual = sqrt_interval(max(Q(0), upper_radical(inner(difference, difference))))[1]
    square = 2*(v[0]**2+v[1]**2)/3
    model_norm = (sqrt_interval(square)[1]+sqrt_interval(square+12*amplitude**2)[1])/2
    source_norm = min(source_norm, model_norm+residual)
    error = residual*(source_norm+model_norm)/floor
    if marker is not None:
        sin_squared = upper_radical(1-inner(q, marker)**2/inner(marker, marker))
        sine = sqrt_interval(max(Q(0), sin_squared))[1]
        error += min(source_norm, model_norm)**2*min(9, 288*sine)/floor
    return error, amplitude, v, (c, s), source_norm


def pair_test(result, problem):
    if "shear" in problem:
        shear = Q(problem["shear"])
        outer = list(map(Q, result["all_physical_shears_between"]))
        included = list(map(Q, result["included_physical_shear_interval"]))
        if not outer or not outer[0] <= shear <= outer[1]:
            result["pair_test"] = "excluded"
        elif included and included[0] <= shear <= included[1]:
            result["pair_test"] = "attained_or_approached"
        else:
            result["pair_test"] = "undecided_by_comparison"
    return result


def evaluate(problem):
    x = Q(problem.get("fraction_from_voigt", "1/2"))
    accuracy = Q(problem.get("accuracy", "1/100000"))
    if not 0 <= x <= 1 or accuracy <= 0:
        raise ValueError("use a bulk fraction in [0,1] and positive accuracy")
    raw = problem["stiffness"]
    if len(raw) != 6 or any(len(row) != 6 for row in raw):
        raise ValueError("expected a 6 by 6 stiffness in Kelvin order 11,22,33,23,31,12")
    crystal = sp.Matrix([[sp.Rational(Q(v)) for v in row] for row in raw])
    if crystal != crystal.T or any(crystal[:i, :i].det() <= 0 for i in range(1, 7)):
        raise ValueError("the Kelvin stiffness must be symmetric positive definite")
    compliance = crystal.inv()
    a = Q(inner(I, crystal*I)/3)
    b = Q((sp.trace(crystal)-a)/5)
    a_r = Q(3/inner(I, compliance*I))
    b_r = Q(5/inner(D, compliance))
    k = (a-x*(a-a_r))/3
    if "bulk" in problem:
        target = Q(problem["bulk"])
        if "fraction_from_voigt" in problem and target != k:
            raise ValueError("bulk and fraction_from_voigt specify different moduli")
        k = target
        if a_r != a:
            x = (a-3*k)/(a-a_r)
    isotropic = a*J+b*D
    anisotropy = crystal-isotropic
    result = {"physical_hill_bulk_interval": [str(a_r/3), str(a/3)], "prescribed_physical_bulk": str(k)}
    if not a_r <= 3*k <= a:
        result["all_physical_shears_between"] = result["included_physical_shear_interval"] = []
        return pair_test(result, problem)
    if anisotropy == sp.zeros(6):
        result["all_physical_shears_between"] = result["included_physical_shear_interval"] = [str(b/2)]*2
        return pair_test(result, problem)
    h = Q(problem.get("weak_scale", max(map(abs, anisotropy))))
    if h <= 0:
        raise ValueError("weak_scale must be positive")
    floor, ceiling = min(a, b), max(a, b)
    f = anisotropy/h
    norm_f = sqrt_interval(Q(inner(f, f)))[1]
    fixed = a == a_r
    marker = None if fixed else D*((crystal if x <= Q(1, 2) else compliance)*I)
    axes = ("x", "y", "z") if "axis" not in problem else (problem["axis"],)
    planes = ("mixed", "transverse") if "plane" not in problem else (problem["plane"],)
    if any(axis not in ("x", "y", "z") for axis in axes) or any(p not in ("mixed", "transverse") for p in planes):
        raise ValueError("use axis x, y or z and plane mixed or transverse")
    trials = [(fit_plane(f, marker, axis, plane, floor, norm_f), axis, plane) for axis in axes for plane in planes]
    (fit_error, amplitude, v, rotation, norm_f), axis, plane = min(trials, key=lambda trial: trial[0][0])
    eta = h*norm_f/floor
    lower = max(1-eta, Q(1/inner(compliance, isotropic)))
    upper = min(1+eta, Q(inner(crystal, J/a+D/b)))
    contrast = upper*ceiling/(lower*floor)
    error = max(1/lower-1, 1-1/upper)
    if not fixed and x not in (0, 1):
        error += contrast**2*(1-lower**2/upper)/lower
    error = error*norm_f**2/floor+fit_error
    matrices = wave_matrices(a, b, amplitude, v)
    if fixed:
        negative = support_bounds(matrices, Q(0), Q(-1), accuracy/4)
        low = -negative[1], -negative[0]
        high = support_bounds(matrices, Q(0), Q(1), accuracy/4)
    else:
        low, high = weak_section(a, b, amplitude, v, matrices, x, accuracy/2)
    step = accuracy/4
    outer = [Q(t) for t in outward((max(0, low[0]-error), high[1]+error), step)]
    inner_low, inner_high = -((-(low[1]+error))//step)*step, ((high[0]-error)//step)*step
    if "axis" not in problem and "plane" not in problem:
        general, included, model = unrestricted_markers(
            f, marker, a, b, x, h, norm_f, compliance, isotropic, step)
        outer = [max(outer[0], general[0]), min(outer[1], general[1])]
        inner_low, inner_high = min(inner_low, included[0]), max(inner_high, included[1])
        result["unrestricted_degree_two_comparison"] = model
    result.update({"weak_scale": str(h), "fixed_bulk_uses_full_shear_projection": fixed,
                   "comparison_model": {"reference": [str(a), str(b)], "axis": axis, "plane": plane,
                                        "coupling_direction_in_plane": list(map(str, rotation)),
                                        "coupling_amplitude": str(amplitude), "shear_marker": list(map(str, v))},
                   "scaled_endpoint_error_upper": outward((error, error), step)[1],
                   "all_physical_shears_between": [str(max(b_r, b-h*h*outer[1])/2), str(min(b, b-h*h*outer[0])/2)],
                   "included_physical_shear_interval": ([str((b-h*h*inner_high)/2), str((b-h*h*inner_low)/2)]
                                                       if inner_low <= inner_high else [])})
    return pair_test(result, problem)


def check_example():
    q = sp.eye(6)[:, 5]
    h = sp.Rational(1, 10000)
    base = 4*J+D
    dev = D*sp.diag(1, -1, 0, -sp.S.Half, sp.S.Half, 0)*D
    residual = (q*q.T-D/5)/1000
    crystal = base+h*(dev+h*(I*q.T+q*I.T)+residual)
    case = {"stiffness": crystal.tolist(), "fraction_from_voigt": "3/4", "weak_scale": str(h)}
    result = evaluate(case)
    error = Q(result["scaled_endpoint_error_upper"])
    included = list(map(Q, result["included_physical_shear_interval"]))
    if not 0 < error < Q(1, 100) or len(included) != 2 or included[0] >= included[1]:
        raise ArithmeticError("the crystal with a quartic component lost its finite inclusion")
    if result["physical_hill_bulk_interval"] != ["13333334399999999/10000000800000000", "4/3"]:
        raise ArithmeticError("the very narrow rational Hill bulk interval was lost")
    lo, hi = Q(49997, 50000), Q(50003, 50000)
    uniform = (Q(579, 1000)**2*(max(1/lo-1, 1-1/hi)+(4*hi/lo)**2*(1-lo**2/hi)/lo)
               +Q(1157, 10**6))
    if not Q(1, 18)+uniform < Q(29, 500) < Q(3, 25) < Q(11, 90)-uniform:
        raise ArithmeticError("the uniform physical shear band in (223) failed")
    fixed = evaluate({"stiffness": (base+h*dev).tolist(), "weak_scale": str(h)})
    if not fixed["fixed_bulk_uses_full_shear_projection"] or not fixed["included_physical_shear_interval"]:
        raise ArithmeticError("the fixed-bulk shear projection comparison failed")
    for bulk, shear, expected in (("4/3", "1/2", "attained_or_approached"),
                                  ("4/3", "1", "excluded"), ("2", "1/2", "excluded")):
        test = evaluate({"stiffness": base.tolist(), "bulk": bulk, "shear": shear})
        if test["pair_test"] != expected:
            raise ArithmeticError("the prescribed physical pair test failed")
    h = sp.Rational(1, 10**6)
    axial = sp.Matrix([1, 1, -2, 0, 0, 0])
    dev = D*sp.diag(2, -2, 0, -1, 1, 0)*D
    crystal = sp.eye(6)+h*(dev+(I*axial.T+axial*I.T)/10)
    test = evaluate({"stiffness": crystal.tolist(), "weak_scale": h,
                     "fraction_from_voigt": 1, "shear": (1-h*h/3)/2})
    general = test["unrestricted_degree_two_comparison"]
    if (test["pair_test"] != "excluded" or Q(general["scaled_comparison_error_upper"]) > Q(1, 200000)
            or test["prescribed_physical_bulk"] != "149999999999773/449999999999400"):
        raise ArithmeticError("the cofactor comparison lost the rational Reuss-side exclusion")
    return result


if __name__ == "__main__":
    try:
        result = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Q))
        print(json.dumps(result, indent=2))
    except (ValueError, TypeError, KeyError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
