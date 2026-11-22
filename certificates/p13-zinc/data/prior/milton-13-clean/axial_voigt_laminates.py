"""Trace-maximal tensors and finite laminate depths for the axial family (136)."""

import functools
import itertools
import json
import sys
from fractions import Fraction

import sympy as sp

from hill_shear_slices import PAIRS, evaluate as shear_slices


def rational(value):
    return sp.Rational(Fraction(value))


def spherical_moment():
    return sp.Matrix([[sp.Rational(int(i == j and k == l) + int(i == k and j == l)
                                  + int(i == l and j == k), 15)
                       for k, l in PAIRS] for i, j in PAIRS])


def test_moment(moment):
    """The matrix entries are moments of (x², y², z², yz, zx, xy) for unit axes."""
    if moment.shape != (6, 6):
        raise ValueError("moment must be a 6 by 6 matrix")
    entries = {}
    for a, ij in enumerate(PAIRS):
        for b, kl in enumerate(PAIRS):
            key = tuple(sorted(ij+kl))
            if key in entries and sp.simplify(entries[key]-moment[a, b]) != 0:
                return {"attainable_on_trace_face": False, "reason": "fourth moment is not fully symmetric"}
            entries[key] = moment[a, b]
    if sp.simplify(sum(moment[:3, :3])-1) != 0:
        return {"attainable_on_trace_face": False, "reason": "double trace differs from one"}
    block = moment
    rank = 0
    while block.rows and not block.is_zero_matrix:
        pivot = next((i for i in range(block.rows) if block[i, i] > 0), None)
        if pivot is None:
            return {"attainable_on_trace_face": False, "reason": "moment is not positive semidefinite"}
        keep = [i for i in range(block.rows) if i != pivot]
        column = block.extract(keep, [pivot])
        block = block.extract(keep, keep)-column*column.T/block[pivot, pivot]
        rank += 1
    return {"attainable_on_trace_face": True, "minimum_axis_lines_for_tensor": rank,
            "binary_laminate_depth_upper_for_tensor": rank-1,
            "is_joint_voigt_corner": (moment-spherical_moment()).applyfunc(sp.simplify).is_zero_matrix}


def prescribed_axes(pairs):
    """Combine repeated unoriented lines and form their normalized fourth moment."""
    weights = {}
    for fraction, direction in pairs:
        axis = sp.Matrix(direction)
        if axis.shape != (3, 1) or axis.is_zero_matrix or fraction < 0:
            raise ValueError("expected a nonzero three-component axis and a nonnegative fraction")
        if fraction:
            scale = next(x for x in axis if x != 0)
            line = tuple(sp.simplify(x/scale) for x in axis)
            weights[line] = weights.get(line, 0)+fraction
    if sp.simplify(sum(weights.values())-1) != 0:
        raise ValueError("axis fractions must sum to one")
    moment = sp.zeros(6)
    for coords, weight in weights.items():
        n = sp.Matrix(coords)
        v = sp.Matrix([n[i]*n[j] for i, j in PAIRS])
        moment += weight*v*v.T/n.dot(n)**2
    return [(weight, sp.Matrix(line)) for line, weight in weights.items()], moment.applyfunc(sp.simplify)


def split_depth(axes, include_splits):
    """A plane split changes only the weights of axes lying within that plane."""
    count = len(axes)
    if count > 10:
        # There are ten cubic monomials, so cubics cannot be independent here.
        return {"cubic_axis_tensors_independent": False, "laminate_depth_upper_for_distribution": count-1,
                "split_rule": "Split the first two remaining axes at each node."}
    planes = set()
    for left, right in itertools.combinations(axes, 2):
        normal = left.cross(right)
        planes.add(frozenset(i for i, n in enumerate(axes) if sp.simplify(n.dot(normal)) == 0))

    triples = list(itertools.combinations_with_replacement(range(3), 3))
    cubes = sp.Matrix([[n[i]*n[j]*n[k] for n in axes] for i, j, k in triples])
    independent = cubes.rank() == count

    @functools.cache
    def best(support):
        if len(support) <= 1:
            return 0, ()
        options = []
        for plane in planes:
            group = support & plane
            if len(group) >= 2:
                rest = support-group
                depth = 1+max(best(rest | {i})[0] for i in group)
                options.append((depth, tuple(sorted(group))))
        return min(options)

    all_axes = frozenset(range(count))
    depth = best(all_axes)[0]
    result = {"cubic_axis_tensors_independent": independent,
              "laminate_depth_upper_for_distribution": depth}
    if independent:
        result["minimum_laminate_depth_for_distribution"] = depth
    if include_splits:
        steps = []
        pending = [all_axes]
        seen = set()
        while pending:
            support = pending.pop()
            if support in seen or len(support) < 2:
                continue
            seen.add(support)
            _, group = best(support)
            steps.append({"support": sorted(support), "split_group": list(group)})
            rest = support-set(group)
            pending.extend(rest | {i} for i in reversed(group))
        result["plane_splits"] = steps
    return result


def design(name):
    if name == "seven":
        diagonals = [(1, j, k) for j, k in itertools.product((1, -1), repeat=2)]
        return ([(sp.Rational(2, 15), sp.eye(3).col(i)) for i in range(3)]
                + [(sp.Rational(3, 20), n) for n in diagonals])
    if name == "icosahedral":
        t = (1+sp.sqrt(5))/2
        axes = [(0, 1, t), (0, -1, t), (1, t, 0), (-1, t, 0), (t, 0, 1), (t, 0, -1)]
        return [(sp.Rational(1, 6), n) for n in axes]
    raise ValueError("design must be seven or icosahedral")


def evaluate(problem):
    if sum(key in problem for key in ("moment", "design", "axis_fractions")) != 1:
        raise ValueError("supply one of moment, design, or axis_fractions")
    if "moment" in problem:
        return test_moment(sp.Matrix([[rational(x) for x in row] for row in problem["moment"]]))
    if "design" in problem:
        pairs = design(problem["design"])
    else:
        pairs = [(rational(w), list(map(rational, n))) for w, n in problem["axis_fractions"]]
    distribution, moment = prescribed_axes(pairs)
    out = test_moment(moment)
    out["moment"] = [[str(x) for x in row] for row in moment.tolist()]
    out["axes"] = [[str(w), list(map(str, n))] for w, n in distribution]
    out.update(split_depth([n for _, n in distribution], problem.get("show_splits", False)))
    return out


def check_examples():
    certified = {}
    for name, depth in (("icosahedral", 5), ("seven", 4)):
        data = evaluate({"design": name, "show_splits": True})
        if (not data["is_joint_voigt_corner"] or data["minimum_axis_lines_for_tensor"] != 6
                or data["minimum_laminate_depth_for_distribution"] != depth):
            raise ArithmeticError("sharp corner or depth test failed")
        # Check each reported node for common tractions and the claimed fractions.
        axes = [sp.Matrix([sp.sympify(t) for t in vector]) for _, vector in data["axes"]]
        weights = [sp.sympify(weight) for weight, _ in data["axes"]]
        splits = {tuple(row["support"]): row["split_group"] for row in data["plane_splits"]}

        def verify(w):
            support = tuple(i for i, weight in enumerate(w) if weight)
            if len(support) == 1:
                return 0
            group = splits[support]
            normal = axes[group[0]].cross(axes[group[1]])
            if any(sp.simplify(normal.dot(axes[i])) != 0 for i in group):
                raise ArithmeticError("invalid common plane")
            mass = sum(w[i] for i in group)
            mean = [0]*len(w)
            child_depths = []
            for i in group:
                child = list(w)
                for j in group:
                    child[j] = mass if j == i else 0
                child_depths.append(verify(child))
                for j in range(len(w)):
                    mean[j] += w[i]*child[j]/mass
            if mean != w:
                raise ArithmeticError("incorrect fractions in split")
            return 1+max(child_depths)

        if verify(weights) != depth:
            raise ArithmeticError("incorrect depth of constructed laminate")
        certified[name] = {"axes": len(axes), "depth": depth}
    unit = sp.eye(6)
    for rho in (sp.S.One, sp.Rational(-1, 2)):
        crystal = unit.copy()
        crystal[2, 2] += rho
        result = shear_slices({"stiffness": crystal.tolist(), "bulk": "5/12", "laminate_depth": 3})
        exact_bulk = str((3+rho)/9)
        if (result["voigt_shear"].get("unique_bulk") != exact_bulk
                or result["axial_classification"].get("minimum_laminate_depth_at_voigt_shear") != 4):
            raise ArithmeticError("crystal corner classification failed")
        if result["axial_classification"]["at_laminate_depth"]["voigt_shear_attainable"]:
            raise ArithmeticError("three levels cannot attain the corner")
        if rho == 1:
            boundary = result["joint_voigt_boundary"]
            if (boundary["left_slope_interval"] != ["21/220", "43095/62414"]
                    or boundary["at_prescribed_bulk"]["maximum_shear_interval"] != ["1359269/2483210", "1489/2640"]):
                raise ArithmeticError("corner slope or finite-bulk comparison failed")
    bad = spherical_moment()
    bad[3, 3] = 0
    if test_moment(bad)["attainable_on_trace_face"]:
        raise ArithmeticError("moment symmetry test failed")
    bad = sp.diag(-1, 2, 0, 0, 0, 0)
    if test_moment(bad)["attainable_on_trace_face"]:
        raise ArithmeticError("indefinite normalized moment accepted")
    single = evaluate({"axis_fractions": [["1/3", [1, 2, 3]], ["2/3", [-2, -4, -6]]]})
    if single["minimum_axis_lines_for_tensor"] != 1 or single["minimum_laminate_depth_for_distribution"] != 0:
        raise ArithmeticError("repeated unoriented axes or rank-one moment failed")
    return certified


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, KeyError, TypeError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
