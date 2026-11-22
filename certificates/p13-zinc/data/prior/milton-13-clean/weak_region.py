"""Rational inner and outer tests for the normalized weak-anisotropy region (40)."""

import json
import math
import sys
from fractions import Fraction
from itertools import combinations, product

from axis_texture import sqrt_interval


def wave_vertices(a, b, s, t):
    """Paired hydrostatic and shear energies on the three angular orders."""
    x = (6*s*s/(a+2*b), 3*s*s/b, Fraction(0))
    mixed = (t*t/3, 7*t*t/6, t*t)
    return [(z, ((3*s+k*t)**2/(3*(a+2*b)) + m/b)/5)
            for z, k, m in zip(x, (2, 1, -2), mixed)]


def triangle_bounds(a, b, s, t, h):
    """Vertices in (X,Y), and certified maximum-norm inner and outer errors."""
    vertices = wave_vertices(a, b, s, t)
    if s == t == 0:
        return vertices, (Fraction(0), Fraction(0))
    axial = 2*t*t/3
    norm = (sqrt_interval(axial)[1] + sqrt_interval(axial+12*s*s)[1])/2
    floor = min(a, b)
    margin = floor-abs(h)*norm
    if margin <= 0:
        return vertices, None
    error = abs(h)*norm**3/(floor*margin)
    return vertices, (error, error)


def separating_axes(vertices):
    axes = [(1, 0), (0, 1)]
    for first, second in combinations(vertices, 2):
        if first != second:
            axes.append((second[1]-first[1], first[0]-second[0]))
    return axes


def box_relation(vertices, box):
    """Test containment or separation of an axis-aligned box and a convex hull."""
    corners = list(product(*box))
    inside = True
    for u, v in separating_axes(vertices):
        samples = [u*x+v*y for x, y in vertices]
        extremal = [u*x+v*y for x, y in corners]
        lo, hi = min(samples), max(samples)
        box_lo, box_hi = min(extremal), max(extremal)
        if lo > box_hi or box_lo > hi:
            return "disjoint"
        inside = inside and lo <= box_lo and box_hi <= hi
    return "contained" if inside else "intersects"


def finite_test(vertices, pair, relative, s, t, h):
    x, y = pair
    if min(pair) < 0:
        return "excluded"
    if s == t == 0:
        return "attainable" if x == y == 0 else "excluded"
    if relative is None:
        return "inconclusive"
    lower, upper = relative
    box = [(lower*x, upper*x), (lower*y, upper*y)]
    relation = box_relation(vertices, box)
    if relation == "contained":
        return "attainable"
    return "excluded" if relation == "disjoint" else "inconclusive"


def convex_hull(points):
    points = sorted(set(points))
    if len(points) <= 1:
        return points

    def boundary(sequence):
        kept = []
        for x, y in sequence:
            while len(kept) >= 2:
                (a, b), (c, d) = kept[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                kept.pop()
            kept.append((x, y))
        return kept[:-1]

    return boundary(points) + boundary(reversed(points))


def halfplane_vertices(halfplanes):
    """Vertices of a bounded planar intersection nx*x+ny*y <= offset."""
    points = []
    for (a, b, c), (d, e, f) in combinations(halfplanes, 2):
        det = a*e-b*d
        if det:
            x, y = Fraction(c*e-b*f, det), Fraction(a*f-c*d, det)
            if all(nx*x+ny*y <= offset for nx, ny, offset in halfplanes):
                points.append((x, y))
    return convex_hull(points)


def finite_polygons(vertices, relative, s, t, h, bulk_cap=None):
    """Inner and outer polygons in normalized coordinates for (44)."""
    if s == t == 0:
        return [(0, 0)], [(0, 0)]
    lower, upper = relative
    outer = convex_hull((x/i, y/j) for x, y in vertices
                        for i, j in product((lower, upper), repeat=2))
    if bulk_cap is not None:
        clipped = [p for p in outer if p[0] <= bulk_cap]
        for (x, y), (xx, yy) in zip(outer, outer[1:] + outer[:1]):
            if (x-bulk_cap)*(xx-bulk_cap) < 0:
                clipped.append((bulk_cap, y+(bulk_cap-x)*(yy-y)/(xx-x)))
        outer = convex_hull(clipped)
    # Each half-plane must contain the farthest corner of the comparison box.
    halfplanes = [(-1, 0, 0), (0, -1, 0)]
    for nx, ny in separating_axes(vertices):
        for dx, dy in ((nx, ny), (-nx, -ny)):
            offset = max(dx*x+dy*y for x, y in vertices)
            halfplanes.append((dx*(upper if dx > 0 else lower), dy*(upper if dy > 0 else lower),
                               offset))
    return halfplane_vertices(halfplanes), outer


def round_up(x):
    grid = 10**12
    return Fraction(-((-x.numerator*grid)//x.denominator), grid)


def marker_ratios(eigenvalues):
    q = sorted(map(Fraction, eigenvalues))
    if len(q) != 3 or sum(q) or q[0] == q[-1]:
        raise ValueError("marker_eigenvalues must have three entries, zero sum, and positive norm")
    return q


def hill_bulk_deficit(b, s, t, h, ratios):
    if s == 0 or t == 0:
        return (3*s*s/b,)*2
    if ratios is None:
        return None
    ratios = [q/max(abs(ratios[0]), abs(ratios[-1])) for q in ratios]
    norm2 = sum(q*q for q in ratios)
    den = b*b-2*(h*t)**2/3
    center = 3*s*s*b/den
    correction = -6*s*s*h*t*sum(q**3 for q in ratios)/(den*norm2)
    endpoints = [center+correction/z for z in sqrt_interval(norm2)]
    return min(endpoints), max(endpoints)


def relative_bounds(a, b, s, t, h, ratios):
    """Enclose the comparison constants l and u in (44)."""
    if s == t == 0:
        return Fraction(1), Fraction(1)
    coupling = 3*(h*s)**2/(a*b)
    axial = 2*(h*t)**2/(3*b*b)
    if ratios is None:
        radius = (sqrt_interval(axial)[1] + sqrt_interval(axial+4*coupling)[1])/2
        return (1-radius, 1+radius) if radius < 1 else None

    p = coupling+axial
    norm2 = sum(q*q for q in ratios)
    det = 6*h**3*s*s*t*sum(q**3 for q in ratios)/(a*b*b)

    def root_comparison(z, determinant):
        # Sign of z minus the largest root of the cubic for positive z.
        if 3*z*z < p:
            return -1
        term = z*(z*z-p)*norm2
        if (term >= 0) != (determinant >= 0):
            return 1 if term >= 0 else -1
        residual = term*term*norm2 - determinant*determinant
        cmp = int(residual > 0) - int(residual < 0)
        return cmp if term >= 0 else -cmp

    def upper_root(determinant, hi, *, below_one=False):
        lo = Fraction(0)
        # Extend the precision near loss of positive definiteness.
        steps = 0
        while steps < 85 or (below_one and hi == 1):
            mid = (lo+hi)/2
            comparison = root_comparison(mid, determinant)
            if comparison == 0:
                return mid
            if comparison < 0:
                lo = mid
            else:
                hi = mid
            steps += 1
        return hi

    if root_comparison(Fraction(1), -det) <= 0:
        raise ValueError("the specified crystal is not positive definite at this contrast")
    soft = upper_root(-det, Fraction(1), below_one=True)
    hard = upper_root(det, 1+p)
    return 1-soft, 1+hard


def axial_preparation(q):
    """Preparatory order-zero laminate, in the increasing principal frame of Q."""
    gaps = [q[i+1]-q[i] for i in (0, 1)]
    d = min(gaps)
    i = gaps.index(d)
    if d == 0:
        return {"axial_index_in_sorted_frame": 2 if i == 0 else 0}
    squares = [math.prod(x+d-y for y in q) / (3*d*math.prod(x-y for y in q if x != y))
               for x in q]
    fraction = 1/(3*d*sum(squares[j]/(q[j]-q[i]) for j in range(3) if j != i))
    return {"squared_layer_normal": list(map(str, squares)),
            "rotated_fraction": str(fraction), "shift": str(d)}


def evaluate(problem):
    a, b = map(Fraction, problem["reference"])
    s, t = map(Fraction, problem["perturbation"])
    h = Fraction(problem["contrast"])
    if min(a, b) <= 0 or h == 0:
        raise ValueError("positive reference eigenvalues and nonzero contrast are required")
    vertices, errors = triangle_bounds(a, b, s, t, h)
    ratios = marker_ratios(problem["marker_eigenvalues"]) if "marker_eigenvalues" in problem else None
    relative = relative_bounds(a, b, s, t, h, ratios)
    bulk_end = hill_bulk_deficit(b, s, t, h, ratios) if relative is not None else None
    result = {"normalized_vertices": [list(map(str, pair)) for pair in vertices]}
    if errors is not None:
        result["inner_error_upper"], result["outer_error_upper"] = map(
            lambda x: str(round_up(x)), errors)
    else:
        result["square_error_bound"] = "outside the contrast range of (41)"
    if relative is not None:
        result["relative_stiffness_bounds"] = list(map(str, relative))
        if bulk_end is not None:
            result["maximum_bulk_deficit_enclosure"] = list(map(str, bulk_end))
        if problem.get("include_polygons"):
            inner, outer = finite_polygons(vertices, relative, s, t, h,
                                           None if bulk_end is None else bulk_end[1])
            result["attainable_polygon"] = [list(map(str, p)) for p in inner]
            result["outer_polygon"] = [list(map(str, p)) for p in outer]
    if "normalized_pair" in problem:
        x, y = map(Fraction, problem["normalized_pair"])
        result["pair_test"] = ("excluded" if bulk_end is not None and x > bulk_end[1]
                               else finite_test(vertices, (x, y), relative, s, t, h))
    if ratios is not None:
        result["order_zero_preparation"] = axial_preparation(ratios)
    return result


def check_example():
    data = {"reference": [1, 1], "perturbation": ["2/3", 1], "contrast": "1/1000"}
    answer = evaluate(data)
    if (answer["normalized_vertices"] != [["8/9", "19/45"], ["4/3", "13/30"], ["0", "1/5"]]
            or Fraction(answer["outer_error_upper"]) >= Fraction("0.0044")):
        raise ArithmeticError("triangle or error bound mismatch")
    radius = Fraction(answer["inner_error_upper"])
    vertices = [tuple(map(Fraction, p)) for p in answer["normalized_vertices"]]
    for x in ("0.88", "0.90"):
        for y in ("0.37", "0.41"):
            if evaluate(dict(data, normalized_pair=[x, y]))["pair_test"] != "attainable":
                raise ArithmeticError("a rectangle corner failed the inner test")
            square = [(Fraction(z)-radius, Fraction(z)+radius) for z in (x, y)]
            if box_relation(vertices, square) != "contained":
                raise ArithmeticError("the stated error square escapes the triangle")
    example = dict(data, contrast="1/25", marker_eigenvalues=[-3, 1, 2])
    included = evaluate(dict(example, normalized_pair=["8/9", "39/100"]))
    excluded = evaluate(dict(example, normalized_pair=["8/9", "12/25"]))
    if included["pair_test"] != "attainable" or excluded["pair_test"] != "excluded":
        raise ArithmeticError("finite-contrast pair checks failed")
    prepare = included["order_zero_preparation"]
    if prepare["squared_layer_normal"] != ["1/5", "0", "4/5"] or prepare["rotated_fraction"] != "4/9":
        raise ArithmeticError("biaxial preparation mismatch")
    answer["finite_contrast_example"] = included
    return answer


if __name__ == "__main__":
    try:
        answer = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
