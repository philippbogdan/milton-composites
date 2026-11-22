"""Exact tensor region and layer constructions for C = b T + H tensor H."""

import json
import sys
from fractions import Fraction


THIRD = Fraction(1, 3)


def weighted_swaps(source, target):
    """Mix ordered principal values to reach any point in their rotation hull."""
    values = list(source)
    steps = []
    for i in (0, 1):
        if values[i] == target[i]:
            continue
        j = 1 if i == 0 and target[0] <= values[1] else 2
        f = (target[i]-values[i])/(values[j]-values[i])
        normal = [int(k != i and k != j) for k in range(3)]
        bisector = [1-z for z in normal]
        steps.append({"swap_axes": [i, j], "rotated_fraction": str(f),
                      "voigt_normal": normal, "reuss_normal": bisector})
        values[j] += values[i]-target[i]
        values[i] = target[i]
    if values != list(target):
        raise ArithmeticError("principal-value construction failed")
    return steps


def evaluate(problem):
    b = Fraction(problem["b"])
    director = list(map(Fraction, problem["director_eigenvalues"]))
    if len(director) != 3 or b <= 0 or sum(director) == 0:
        raise ValueError("expected three director eigenvalues with nonzero trace and b > 0")
    trace = sum(director)
    source = sorted(x/trace for x in director)
    y0 = trace*trace
    source_norm = sum(x*x for x in source)
    if y0*(Fraction(1, 2)-source_norm) <= b:
        raise ValueError("the specified rank-one crystal is not positive definite")

    def bulk(reciprocal_amplitude):
        return 1/(9*reciprocal_amplitude)-2*b/3

    first = 1/y0
    last = first+(source_norm-THIRD)/b
    recip = [1/x for x in source]
    below = max(x for x in recip if x <= 3)
    above = min(x for x in recip if x >= 3)
    stack_first = first*(1+(3-below)*(above-3)/9)
    stack_last = first+2*(THIRD-source[0])*(source[2]-THIRD)/b
    result = {"shear_modulus": str(b/2),
              "full_isotropic_bulk_interval": list(map(str, (bulk(last), bulk(first)))),
              "single_stack_isotropic_bulk_interval": list(map(str, (bulk(stack_last), bulk(stack_first))))}
    if "normal_squares" in problem:
        weights = list(map(Fraction, problem["normal_squares"]))
        if len(weights) != 3 or min(weights) < 0 or sum(weights) != 1:
            raise ValueError("normal_squares must be three nonnegative fractions summing to one")
        mean = trace/3
        h = sum(q*x for q, x in zip(weights, director))
        transverse = sum(q*(x-h)**2 for q, x in zip(weights, director))
        g = sum((x-mean)**2 for x in director)/5
        chi = (1+2*transverse/b)/(3*h*(2*mean-h))
        slope = -g-5*g*(mean**2+2*g/3)/(h*(3*h+2*mean))
        result["contrast_path_at_one"] = {"bulk": str((1/chi-2*b)/3),
                                          "shifted_bulk_reciprocal": str(chi),
                                          "shear_eigenvalue_derivative": str(slope)}
    target = sorted(map(Fraction, problem.get("target_shape", [THIRD]*3)))
    if len(target) != 3 or sum(target) != 1:
        raise ValueError("target_shape must contain three eigenvalues that sum to one")
    possible = source[0] <= target[0] and target[2] <= source[2]
    result["shape_attainable"] = possible
    if "target_amplitude" in problem:
        y = Fraction(problem["target_amplitude"])
        if y <= 0:
            raise ValueError("target_amplitude must be positive")
        result["target_attainable"] = False
    if possible:
        upper = first+(source_norm-sum(x*x for x in target))/b
        result["amplitude_interval"] = [str(1/upper), str(y0)]
        result["endpoint_swaps"] = weighted_swaps(source, target)
        if "target_amplitude" in problem and first <= 1/y <= upper:
            result["target_attainable"] = True
            f = (1/y-first)/(upper-first) if first < upper else 0
            result["fraction_of_reuss_preparation"] = str(f)
            if target == [THIRD]*3:
                levels = 1 if stack_first <= 1/y <= stack_last else 2
                if source == target:
                    levels = 0
                result["minimum_layer_levels"] = levels
    return result


def check_example():
    data = {"b": 2, "director_eigenvalues": [1, 2, 2],
            "target_shape": ["1/4", "7/20", "2/5"], "target_amplitude": "200/9"}
    answer = evaluate(data)
    if (answer["amplitude_interval"] != ["400/19", "25"]
            or answer["fraction_of_reuss_preparation"] != "2/3"
            or answer["full_isotropic_bulk_interval"] != ["3/4", "13/9"]
            or answer["single_stack_isotropic_bulk_interval"] != ["31/33", "7/6"]
            or answer["endpoint_swaps"][0]["rotated_fraction"] != "1/4"):
        raise ArithmeticError("rank-one example failed")
    for k, levels in (("3/4", 2), ("31/33", 1), ("1", 1), ("7/6", 1), ("13/9", 2)):
        test = evaluate(dict(data, target_shape=[THIRD]*3, target_amplitude=9*Fraction(k)+12))
        if test["minimum_layer_levels"] != levels:
            raise ArithmeticError("one-stack classification failed")
    for weights, chi, slope in (([1,0,0], "1/5", "-6/17"),
                                (["1/2",0,"1/2"], "2/7", "-482/1935"),
                                ([0,0,1], "1/4", "-8/39")):
        path = evaluate({"b": 1, "director_eigenvalues": [1,1,2],
                         "normal_squares": weights})["contrast_path_at_one"]
        if path["shifted_bulk_reciprocal"] != chi or path["shear_eigenvalue_derivative"] != slope:
            raise ArithmeticError("first-order opening (86) failed")
    return answer


if __name__ == "__main__":
    try:
        answer = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
