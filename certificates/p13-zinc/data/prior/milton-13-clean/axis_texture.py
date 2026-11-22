"""Exact effective-tensor region under rotations about a common fourfold axis."""

import json
import math
import sys
from fractions import Fraction


def penalty_polynomial(p, q, coupling, y, d, o, beta):
    """Coefficients in ascending powers of squared normal tilt in (32)."""
    half = y/2
    cross = 2*(coupling + half)**2
    constant = (p + d + o)*beta - d*o
    linear = y*(p + 2*beta)
    return (half*constant, q*constant + half*linear - cross*beta,
            q*linear + half*y*y - cross*y, q*y*y)


def sign(x):
    return int(x > 0) - int(x < 0)


def minimum_sign(coefficients):
    """Sign of the least value of a rational cubic on [0,infinity)."""
    c0, c1, c2, c3 = coefficients
    disc = c2*c2 - 3*c3*c1
    edge = sign(c0)
    if edge < 0 or disc <= 0 or (c2 >= 0 and disc <= c2*c2):
        return edge
    # The positive local minimum has sign of value - 2*disc**(3/2).
    value = 2*c2**3 - 9*c3*c2*c1 + 27*c3*c3*c0
    interior = -1 if value < 0 else sign(value*value - 4*disc**3)
    return min(edge, interior)


def optimal_beta(p, q, coupling, y, d, o):
    """Rational enclosure of the smallest translation satisfying every wave test."""
    lo, hi = d*o/(d+o+p), d*o/(d+o)
    test = lambda t: minimum_sign(penalty_polynomial(p, q, coupling, y, d, o, t))
    if test(lo) == 0:
        return lo, lo
    for _ in range(85):
        mid = (lo + hi)/2
        if mid == lo or mid == hi:
            break
        value = test(mid)
        if value == 0:
            return mid, mid
        if value < 0:
            lo = mid
        else:
            hi = mid
    if isinstance(lo, Fraction):
        simple = ((lo + hi)/2).limit_denominator(10**8)
        if lo <= simple <= hi and test(simple) == 0:
            return simple, simple
    return lo, hi


def sqrt_interval(value):
    u, v = math.isqrt(value.numerator), math.isqrt(value.denominator)
    if u*u == value.numerator and v*v == value.denominator:
        return (Fraction(u, v),)*2
    scale = 2**100
    n = math.isqrt(value.numerator*scale**2 // value.denominator)
    return Fraction(n, scale), Fraction(n+1, scale)


def evaluate(problem):
    if "cubic" in problem:
        a, d, o = map(Fraction, problem["cubic"])
        if min(a, d, o) <= 0:
            raise ValueError("cubic eigenvalues must be positive")
        parameters = ((2*a+d)/3, (a+2*d)/3, (a-d)/3, o, d, o)
    else:
        parameters = tuple(map(Fraction, problem["axis_parameters"]))
    p, q, coupling, y, d, o = parameters
    if min(p, q, y, d, o) <= 0 or p*q <= 2*coupling**2:
        raise ValueError("the fourfold-axis stiffness must be positive definite")
    lo, hi = optimal_beta(*parameters)
    scalar_min = [hi + sqrt_interval((d-hi)*(o-hi))[0], lo + sqrt_interval((d-lo)*(o-lo))[1]]
    if d == o:
        scalar_min = [d, d]
    result = {"translation_interval": list(map(str, (lo, hi))),
              "minimum_scalar_planar_stiffness_enclosure": list(map(str, scalar_min)),
              "maximum_scalar_planar_stiffness": str((d+o)/2)}
    if lo == hi:
        c0, c1, c2, c3 = penalty_polynomial(*parameters, lo)
        if c0 == 0:
            result["optimal_squared_tilt"] = "0"
        else:
            sl, sh = sqrt_interval(c2*c2 - 3*c3*c1)
            if sl == sh:
                result["optimal_squared_tilt"] = str((sl-c2)/(3*c3))
    if "planar_target_eigenvalues" in problem:
        x1, x2 = map(Fraction, problem["planar_target_eigenvalues"])
        capacity = d+o-x1-x2
        feasible = min(x1, x2) >= min(d, o) and capacity >= 0
        if feasible and x1*x2 < d*o:
            if capacity == 0:
                feasible = False
            else:
                threshold = (d*o-x1*x2)/capacity
                feasible = minimum_sign(penalty_polynomial(*parameters, threshold)) <= 0
        result["attainable_with_common_axis"] = bool(feasible)
    return result


def check_examples():
    axis = {"cubic": [1, 1, "1/2"], "planar_target_eigenvalues": ["3/5", "4/5"]}
    oblique = {"axis_parameters": [16, 1, "5/2", 1, 5, 4]}
    a = evaluate(axis)
    b = evaluate(oblique)
    excluded = evaluate(dict(oblique, planar_target_eigenvalues=["4464/1000"]*2))
    included = evaluate(dict(oblique, planar_target_eigenvalues=["4465/1000"]*2))
    if (not a["attainable_with_common_axis"] or a["translation_interval"] != ["1/5"]*2
            or a["optimal_squared_tilt"] != "0" or b["translation_interval"] != ["1"]*2
            or b["optimal_squared_tilt"] != "1" or excluded["attainable_with_common_axis"]
            or not included["attainable_with_common_axis"]):
        raise ArithmeticError("axis texture examples failed")
    return {"cubic_benchmark": a, "oblique_example": b}


if __name__ == "__main__":
    try:
        answer = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
