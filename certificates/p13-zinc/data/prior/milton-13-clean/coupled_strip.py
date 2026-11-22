"""Exact inner shear intervals for the coupled crystal of (52)."""

import json
import sys
from fractions import Fraction

from axis_texture import sqrt_interval


def shear_polynomial(s, b, d, mixed):
    """Coefficients of F(2m;s) in ascending powers of physical shear m."""
    p = b-d
    k = 2/(s+2*b) + (1 if mixed else 2)/b
    constant = 5*b-d-k*b*b
    linear = -5+2*k*b
    quadratic = -k
    if mixed:
        constant -= p
        linear += 2
        quadratic -= 1/p
    return constant, 2*linear, 4*quadratic


def shear_root(s, b, d, mixed):
    coefficients = shear_polynomial(s, b, d, mixed)
    constant, linear, quadratic = coefficients
    disc = linear*linear-4*quadratic*constant
    bounds = sqrt_interval(disc)
    if linear >= 0:
        interval = [(linear+t)/(-2*quadratic) for t in bounds]
    else:
        interval = [2*constant/(t-linear) for t in reversed(bounds)]
    return {"polynomial": list(map(str, coefficients)),
            "root_enclosure": list(map(str, interval))}


def evaluate(problem):
    a, b, coupling = (Fraction(problem[key]) for key in ("hydro", "shear", "coupling_squared"))
    if min(a, b) <= 0 or not 0 < coupling < a*b:
        raise ValueError("expected a,b > 0 and 0 < coupling_squared < a*b")
    s_reuss = a-coupling/b
    d = coupling/(a+2*b)
    result = {"bulk_interval": [str(s_reuss/3), str(a/3)],
              "common_lower_shear": shear_root(a, b, d, True),
              "common_upper_shear": shear_root(s_reuss, b, d, False)}
    if "bulk" in problem:
        s = 3*Fraction(problem["bulk"])
        if not s_reuss <= s <= a:
            raise ValueError("requested bulk outside the Hill interval")
        result["lower_shear_at_bulk"] = shear_root(s, b, d, True)
        result["upper_shear_at_bulk"] = shear_root(s, b, d, False)
    return result


def check_example():
    answer = evaluate({"hydro": 1, "shear": 1, "coupling_squared": "2/3", "bulk": "2/9"})
    if answer["bulk_interval"] != ["1/9", "1/3"]:
        raise ArithmeticError("incorrect Hill interval")
    for key, expected in (("common_lower_shear", [49, 14, -248]),
                          ("common_upper_shear", [121, 90, -720])):
        c, ell, q = map(Fraction, answer[key]["polynomial"])
        if [x/c for x in (c, ell, q)] != [Fraction(x, expected[0]) for x in expected]:
            raise ArithmeticError("incorrect endpoint quadratic")
    for key in ("common_lower_shear", "common_upper_shear", "lower_shear_at_bulk", "upper_shear_at_bulk"):
        c, ell, q = map(Fraction, answer[key]["polynomial"])
        lo, hi = map(Fraction, answer[key]["root_enclosure"])
        if not (0 < lo <= hi and c+lo*(ell+q*lo) >= 0 >= c+hi*(ell+q*hi)):
            raise ArithmeticError("incorrect positive-root enclosure")
    if Fraction(answer["common_upper_shear"]["root_enclosure"][0]) <= Fraction(
            answer["common_lower_shear"]["root_enclosure"][1]):
        raise ArithmeticError("expected a positive-width common shear interval")
    return answer


if __name__ == "__main__":
    try:
        answer = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
