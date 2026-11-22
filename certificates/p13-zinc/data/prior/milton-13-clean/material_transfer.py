"""Bound the location of a simultaneously attained isotropic pair for a second crystal.

Supply aligned rational Kelvin matrices 'stiffness' and 'target_stiffness',
and a physical source 'bulk' and 'shear'. Equation (190) is conditional on
source attainability. All enclosures use rational arithmetic or exact radicals.
"""

import json
import sys
from fractions import Fraction

import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, J


def order_bounds(source_inverse, target, target_inverse, source):
    relative = source_inverse*target
    intervals = relative.charpoly().as_poly().intervals(eps=sp.Rational(1, 2**64))
    low = max(intervals[0][0][0], 1/sp.trace(target_inverse*source))
    high = min(intervals[-1][0][1], sp.trace(relative))
    return low, high


def observable_interval(source, target, target_inverse, projector, value, lower, upper):
    """Optimize the two bounds of (190) over the scalar multiplier."""
    rank = sp.trace(projector)

    def mean(matrix):
        return sp.trace(projector*matrix)/rank

    gap = mean(source)-value
    if gap < 0:
        return None
    compliance = mean(target_inverse)
    mixed = mean(source*target_inverse)
    variance = mean(source*target_inverse*source)-mixed**2/compliance
    covariance = abs(mean(source)-mixed/compliance)
    width = mean(target)-1/compliance
    remainder = variance*width-covariance**2
    if gap > upper*variance:
        return None
    minimum, maximum = sp.S.Zero, sp.sqrt(width)
    if variance != 0:
        small = gap/upper
        minimum = max(0, (sp.sqrt(small)*covariance-sp.sqrt((variance-small)*remainder))/variance)
        large = gap/lower
        if large*width < covariance**2:
            maximum = (sp.sqrt(large)*covariance+sp.sqrt((variance-large)*remainder))/variance
    return [sp.simplify(mean(target)-maximum**2), sp.simplify(mean(target)-minimum**2)]


def evaluate(problem):
    c, s = map(sp.Matrix, crystal_matrices(problem))
    other_c, other_s = map(sp.Matrix, crystal_matrices({"stiffness": problem["target_stiffness"]}))
    k, m = sp.Rational(problem["bulk"]), sp.Rational(problem["shear"])
    if min(k, m) <= 0:
        raise ValueError("bulk and shear must be positive")
    low, high = order_bounds(s, other_c, other_s, c)
    out = {"stiffness_order_factors": list(map(str, (low, high)))}
    for name, projector, loading in (("bulk", J, 3*k), ("shear", D, 2*m)):
        strain = observable_interval(c, other_c, other_s, projector, loading, low, high)
        stress = observable_interval(s, other_s, other_c, projector, 1/loading, 1/high, 1/low)
        if strain is None or stress is None:
            return {**out, "source_pair_excluded": True}
        left = max(strain[0], 1/stress[1], low*loading)
        right = min(strain[1], 1/stress[0], high*loading)
        if left > right:
            return {**out, "source_pair_excluded": True}
        factor = 3 if name == "bulk" else 2
        out["transferred_"+name+"_interval"] = [str(sp.simplify(x/factor)) for x in (left, right)]
    out["conditional_on_source_attainability"] = True
    return out


def check_examples():
    c = sp.diag(1, 1, 2, 1, 1, 1)
    def run(a, b, k, m):
        return evaluate({"stiffness": a.tolist(), "target_stiffness": b.tolist(), "bulk": k, "shear": m})

    known = sp.diag(1, 1, sp.Rational(32, 305), 1, 1, 1)
    scaled = run(known, 3*known, "8/45", "2/5")
    if scaled["transferred_bulk_interval"] != ["8/15"]*2 or scaled["transferred_shear_interval"] != ["6/5"]*2:
        raise ArithmeticError("scaled interior point failed to transfer exactly")
    target = sp.diag(1, 1, 2, sp.Rational(5, 4), sp.Rational(5, 4), 1)
    point = run(c, target, "4/9", "17/30")
    if point["transferred_bulk_interval"] != ["4/9"]*2:
        raise ArithmeticError("the sharp Voigt bulk moved off its side")
    lo, hi = map(sp.sympify, point["transferred_shear_interval"])
    if lo < sp.Rational(37, 60)-sp.Rational(1, 100) or hi > sp.Rational(37, 60):
        raise ArithmeticError("the shear escaped its quadratic perturbation bound")
    iso = run(sp.eye(6),sp.eye(6), "1/3", "1/2")
    if iso["transferred_shear_interval"] != ["1/2"]*2:
        raise ArithmeticError("isotropic transfer failed")
    if not run(known, target, 1, 1).get("source_pair_excluded"):
        raise ArithmeticError("the Hill exclusion failed")
    return point


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
