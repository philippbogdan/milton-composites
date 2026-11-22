"""Exact isotropic-pair tests for a single stack of rotated crystals.

Supply 'cubic' eigenvalues [a,d,o] for the all-directions cubic test, or a
rational 'cartesian_energy' matrix, 'normals' and 'shear' for the exact bulk
interval using those normals. Add 'bulk' to check one pair and get fractions.
Alternatively, supply a rational Kelvin 'stiffness' alone to test both Hill
shear values over all normals and fractions (uses SymPy).
"""

import json
import sys
from fractions import Fraction

import numpy as np

from energy_bounds import METRIC, crystal_matrices, integer_matrix, inverse, positive_integer, rational_lift


W = np.diag(METRIC)
WINV = np.diag([Fraction(1, int(w)) for w in METRIC])
TRACE = np.array([1, 1, 1, 0, 0, 0])


def layer_data(material, normal):
    n = np.array([Fraction(v) for v in normal], dtype=object)
    if n.shape != (3,) or n @ n == 0:
        raise ValueError("each material normal must be a nonzero three-vector")
    axial = (np.outer(n, n) / (n @ n))[[0, 1, 2, 1, 2, 0], [0, 1, 2, 2, 0, 1]]
    planar = TRACE - axial
    lift = rational_lift(n)
    gamma = lift @ inverse(lift.T @ material @ lift) @ lift.T
    reduced = material - material @ gamma @ material
    h = axial @ W @ gamma @ W @ axial
    s = planar @ reduced @ planar / 2
    return [h, (np.trace(gamma @ W) - h)/2, axial @ W @ gamma @ material @ planar / 2,
            s, (np.trace(WINV @ reduced) - s)/2]


def isotropic_data(a, b):
    return [3/(a + 2*b), 1/b, (a - b)/(a + 2*b), 3*a*b/(a + 2*b), b]


def minimize_on_basis(matrix, rhs, objective, basis, allowed):
    """Primal simplex with Bland's rule and a known feasible basis."""
    basis = list(basis)
    while True:
        transform = inverse(matrix[:, basis])
        weights = transform @ rhs
        dual = objective[basis] @ transform
        reduced = objective - dual @ matrix
        entering = next((i for i in allowed if reduced[i] < 0), None)
        if entering is None:
            return basis, weights, reduced, dual
        direction = transform @ matrix[:, entering]
        eligible = [j for j in range(len(rhs)) if direction[j] > 0]
        if not eligible:
            raise ArithmeticError("unbounded layer-fraction objective")
        leaving = min(eligible, key=lambda j: (weights[j]/direction[j], basis[j]))
        basis[leaving] = entering


def hull_membership(points, target, coordinate=None):
    """Match affine constraints on fractions and optionally optimize one average."""
    columns = np.array([[Fraction(1), *p] for p in points], dtype=object).T
    rhs = np.array([Fraction(1), *target], dtype=object)
    signs = np.where(rhs < 0, -1, 1)
    rows, count = columns.shape
    matrix = np.column_stack((signs[:, None]*columns, np.eye(rows, dtype=int)))
    rhs *= signs
    artificial = np.r_[np.zeros(count, dtype=int), np.ones(rows, dtype=int)]
    basis, weights, reduced, dual = minimize_on_basis(
        matrix, rhs, artificial, range(count, count + rows), range(count + rows))
    if artificial[basis] @ weights > 0:
        return {"attainable_with_normals": False,
                "separating_affine_form": [str(x) for x in dual*signs]}

    def layers(indices, fractions):
        return [{"normal_index": i, "weight": str(w)}
                for i, w in zip(indices, fractions) if i < count and w > 0]

    if coordinate is None:
        return {"attainable_with_normals": True, "layers": layers(basis, weights)}

    # With zero artificial objective, strictly positive reduced costs force
    # their variables to vanish. Optimize over this face in both directions.
    face = np.flatnonzero(reduced == 0).tolist()
    objective = np.array([*coordinate, *([0]*rows)], dtype=object)
    extrema = []
    for sign in (1, -1):
        indices, fractions, _, _ = minimize_on_basis(matrix, rhs, sign*objective, basis, face)
        extrema.append((objective[indices] @ fractions, layers(indices, fractions)))
    return {"attainable_with_normals": True, "coordinate_extrema": extrema}


def bulk_slice(points, b):
    constrained = [[h1, sd, j+b*h0, sp+2*b*b*h0] for h0, h1, j, sp, sd in points]
    answer = hull_membership(constrained, [1/b, b, 1, 3*b], [p[0] for p in points])
    if answer["attainable_with_normals"]:
        (low, at_low), (high, at_high) = answer.pop("coordinate_extrema")
        answer["bulk_interval"] = [str(1/high - 2*b/3), str(1/low - 2*b/3)]
        answer["layers_at_minimum_bulk"] = at_high
        answer["layers_at_maximum_bulk"] = at_low
    return answer


def polynomial_value(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value*x + coefficient
    return value


def polynomial_gcd(p, q):
    def trim(coefficients):
        while coefficients and coefficients[-1] == 0:
            coefficients.pop()
        return coefficients

    p, q = trim(list(p)), trim(list(q))
    while q:
        remainder = p.copy()
        while len(remainder) >= len(q):
            start = len(remainder) - len(q)
            factor = remainder[-1]/q[-1]
            for j, value in enumerate(q):
                remainder[start+j] -= factor*value
            trim(remainder)
        p, q = q, remainder
    return p


def isolate_candidate(polynomial, lo, hi, quadratics):
    """Isolate the unique positive cubic root and decide the signs of the weights."""
    signs = []
    for form in quadratics:
        common = polynomial_gcd(polynomial, form)
        # The cubic has a simple positive root strictly between the initial endpoints.
        if polynomial_value(common, lo)*polynomial_value(common, hi) <= 0:
            signs.append(0)
        else:
            signs.append(None)
    initial_width = hi - lo
    while True:
        mid = (lo + hi)/2
        value = polynomial_value(polynomial, mid)
        if value == 0:
            lo = hi = mid
        for i, (q0, q1, q2) in enumerate(quadratics):
            if signs[i] is None:
                center = polynomial_value([q0, q1, q2], mid)
                error = (hi-lo)*(abs(q1) + 2*hi*abs(q2))/2
                if abs(center) > error:
                    signs[i] = 1 if center > 0 else -1
        if None not in signs and (hi-lo)*2**70 <= initial_width:
            break
        if value < 0:
            lo = mid
        elif value > 0:
            hi = mid
    simple = mid.limit_denominator(10**8)
    if lo <= simple <= hi and polynomial_value(polynomial, simple) == 0:
        lo = hi = simple
    return lo, hi, signs


def cubic_stack(a, d, o):
    a, d, o = map(Fraction, (a, d, o))
    if min(a, d, o) <= 0:
        raise ValueError("cubic eigenvalues must be strictly positive")
    if d == o:
        return {"isotropic_stack_exists": True, "bulk": str(a/3),
                "candidate_shear_interval": [str(d/2)]*2, "normal_weights": ["1", "0", "0"]}

    # Each affine form c + u*x + v*y at the candidate direction averages
    # x=3/(a+2b), y=1/b equals this quadratic divided by b*(a+2b).
    def numerator(c, u, v):
        return [a*v, a*c + 3*u + 2*v, 2*c]

    points = [(3/(a+2*d), 1/o), (6/(2*a+d+3*o), (d+o)/(2*d*o)), (3/(a+2*o), 3/(2*d+o))]
    lines = []
    for i in range(3):
        xj, yj = points[(i+1) % 3]
        xk, yk = points[(i+2) % 3]
        lines.append((xj*yk - xk*yj, yj-yk, xk-xj))
    c, u, v = lines[0]
    det = c + u*points[0][0] + v*points[0][1]
    if det:
        forms = [numerator(c/det, u/det, v/det) for c, u, v in lines]
    else:
        # The [100] and [111] abscissae bracket the candidate strictly.
        forms = [numerator(*lines[1])]
    polynomial = [-2*a*d*o, -(a+6*d)*o, 3*a+2*d, Fraction(4)]
    lo, hi, signs = isolate_candidate(polynomial, min(d, o), max(d, o), forms)
    feasible = min(signs) >= 0 if det else signs[0] == 0
    result = {"isotropic_stack_exists": feasible, "bulk": str(a/3),
              "candidate_shear_interval": [str(lo/2), str(hi/2)],
              "polynomial_for_twice_shear_ascending": [str(x) for x in polynomial]}
    if not feasible:
        return result
    if not det:
        x0, x2 = points[0][0], points[2][0]
        forms = [numerator(-x2/(x0-x2), 1/(x0-x2), 0), [0, 0, 0],
                 numerator(x0/(x0-x2), -1/(x0-x2), 0)]
    if lo == hi:
        result["normal_weights"] = [str(polynomial_value(p, lo)/(lo*(a+2*lo))) for p in forms]
    else:
        result["weight_numerators_ascending"] = [[str(v) for v in p] for p in forms]
    return result


def hill_shear_stack(material, compliance):
    """Test the common null vector (Voigt) or common linear factor (Reuss)."""
    import sympy as sp

    hydro = np.outer(TRACE, TRACE)*Fraction(1, 3)
    dev = np.eye(6, dtype=int)-hydro
    a, b = np.trace(hydro @ material), np.trace(dev @ material)/5
    contrast = material-a*hydro-b*dev
    k, m = (1/(3*a), 1/(2*b)) if compliance else (a/3, b/2)
    pair = [str(k), str(m)]
    if not np.any(contrast):
        return {"attainable": True, "bulk_and_shear": pair, "material_normal": "any",
                "azimuth_count": 1, "minimum_orientations": 1}

    matrices = []
    for column in contrast.T:
        xx, yy, zz, yz, zx, xy = map(sp.Rational, column)
        yz, zx, xy = [s/sp.sqrt(2) for s in (yz, zx, xy)]
        matrices.append(sp.Matrix([[xx, xy, zx], [xy, yy, yz], [zx, yz, zz]]))

    if compliance:
        variables = sp.symbols("x y z")
        x = sp.Matrix(variables)
        divisor = sp.Poly(0, *variables, extension=sp.sqrt(2))
        for matrix in matrices:
            form = sp.Poly(x.dot(matrix*x), *variables, extension=sp.sqrt(2))
            if not form.is_zero:
                divisor = sp.gcd(divisor, form)
                if divisor.total_degree() == 0:
                    return {"attainable": False}
        if divisor.total_degree() != 1:
            raise ArithmeticError("nonzero anisotropy must have at least two independent output forms")
        normal = sp.Matrix([divisor.coeff_monomial(v) for v in variables])
    else:
        kernel = sp.Matrix.vstack(*matrices).nullspace()
        if not kernel:
            return {"attainable": False}
        normal, = kernel
    normal = normal / next(v for v in normal if v != 0)
    return {"attainable": True, "bulk_and_shear": pair, "material_normal": [str(sp.simplify(v)) for v in normal],
            "azimuth_count": 3, "minimum_orientations": 2 if np.trace(contrast @ contrast @ contrast) == 0 else 3}


def evaluate(problem):
    if "cubic" in problem:
        return cubic_stack(*problem["cubic"])
    if "stiffness" in problem:
        crystal, compliance = crystal_matrices(problem)
        result = {"voigt_shear": hill_shear_stack(crystal, False), "reuss_shear": hill_shear_stack(compliance, True)}
        for corner in result.values():
            corner["attainable_with_at_most_two_orientations_in_any_geometry"] = corner.get("minimum_orientations") in (1, 2)
        return result
    material = np.array([[Fraction(v) for v in row] for row in problem["cartesian_energy"]], dtype=object)
    if (material.shape != (6, 6) or np.any(material != material.T)
            or not positive_integer(integer_matrix(material)[0])):
        raise ValueError("cartesian_energy must be symmetric positive definite and 6 by 6")
    b = 2*Fraction(problem["shear"])
    if b <= 0 or not problem["normals"]:
        raise ValueError("shear must be positive and normals must be nonempty")
    points = [layer_data(material, n) for n in problem["normals"]]
    if "bulk" not in problem:
        return bulk_slice(points, b)
    a = 3*Fraction(problem["bulk"])
    if a <= 0:
        raise ValueError("bulk must be positive")
    return hull_membership(points, isotropic_data(a, b))


def cubic_controls(low, high, value, derivative):
    first, last = value(low), value(high)
    step = (high - low)/3
    return first, first + step*derivative(low), last - step*derivative(high), last


def two_level_cubic():
    """Check the two-level benchmark interval using four cubic Bernstein controls."""
    crystal = np.eye(6, dtype=int)*Fraction(1)
    turned = crystal.copy()
    turned[0, 0] = turned[1, 1] = Fraction(3, 4)
    turned[0, 1] = turned[1, 0] = Fraction(1, 4)
    turned[5, 5] = Fraction(2)
    mean = (crystal + turned)/2

    def first_layer(normal):
        lift = rational_lift(np.array(normal))
        jump = (turned - crystal) @ lift
        return mean - jump @ inverse(lift.T @ mean @ lift) @ jump.T / 4

    types = [(crystal, [[1, 0, 0], [1, 1, 0], [1, 1, 1]]),
             (first_layer([1, 0, 0]), [[0, 0, 1], [1, 0, 1]]),
             (first_layer([0, 0, 1]), [[1, 0, 0], [1, 0, 1]])]
    rows = []
    for material, normals in types:
        for normal in normals:
            v = layer_data(material, normal)
            rows.append([v[0], v[1], v[4]])

    def lifted(b):
        return np.array([b*(1+2*b), 3*b, 1+2*b, b*b*(1+2*b)], dtype=object)

    def derivative(b):
        return np.array([1+4*b, 3, 2, 2*b+6*b*b], dtype=object)

    low, high = Fraction(81, 125), Fraction(84, 125)
    for control in cubic_controls(low, high, lifted, derivative):
        target = control[1:] / control[0]
        witness = hull_membership(rows, target)
        if not witness["attainable_with_normals"]:
            raise ArithmeticError("two-level shear interval failed")
        weights = [(row["normal_index"], Fraction(row["weight"])) for row in witness["layers"]]
        if (min(w for _, w in weights) <= 0 or sum(w for _, w in weights) != 1
                or any(sum(w*rows[i][j] for i, w in weights) != target[j] for j in range(3))):
            raise ArithmeticError("two-level layer fractions failed")
    y = lifted(Fraction(2, 3))
    weights = np.array([14, 0, 50, 1, 0, 45, 0])
    if np.any((weights @ np.array(rows))*y[0] != 110*y[1:]):
        raise ArithmeticError("two-level example with equal moduli failed")
    return {"bulk": "1/3", "shear_interval": [str(low/2), str(high/2)],
            "relative_weights_at_shear_one_third": weights.tolist()}


def check_examples():
    excluded = cubic_stack(1, 1, Fraction(1, 2))
    cubic = cubic_stack(Fraction(130, 17), Fraction(1, 2), 1)
    if (excluded["isotropic_stack_exists"] or cubic.get("candidate_shear_interval") != ["13/34"]*2
            or cubic.get("normal_weights") != ["5/13", "213/833", "3895/10829"]):
        raise ArithmeticError("cubic stack example failed")

    material = np.diag(list(map(Fraction, [1, 2, 4, 2, 2, 2])))
    normals = [[1, 0, 0], [1, 1, 1], [1, 0, 2], [1, 2, 0], [2, 1, 1], [0, 0, 1]]
    points = [layer_data(material, n) for n in normals]
    inv = inverse(np.array([[1, *p] for p in points], dtype=object).T)
    low, high = 2*Fraction(6499, 10000), 2*Fraction(6501, 10000)
    margins = []
    for a in (3*Fraction(619, 1000), 3*Fraction(621, 1000)):
        def lifted(b):
            return np.array([1, *isotropic_data(a, b)], dtype=object) * (b*(a+2*b))

        def derivative(b):
            return np.array([a+4*b, 3, 2, a-2*b, 6*a*b, 2*a*b+6*b*b], dtype=object)

        for control in cubic_controls(low, high, lifted, derivative):
            margins.append(min(inv @ control)/control[0])
    if min(margins) <= 0:
        raise ArithmeticError("stack rectangle certificate failed")
    b = Fraction(13, 10)
    interval = bulk_slice(points, b)
    if interval.get("bulk_interval") != ["140972/227895", "13858/22215"]:
        raise ArithmeticError("stack bulk interval failed")
    for k, endpoint in zip(interval["bulk_interval"], ("minimum", "maximum")):
        layers = interval[f"layers_at_{endpoint}_bulk"]
        fractions = [Fraction(layer["weight"]) for layer in layers]
        target = isotropic_data(3*Fraction(k), b)
        averaged = [sum(w*points[layer["normal_index"]][i] for w, layer in zip(fractions, layers))
                    for i in range(5)]
        if sum(fractions) != 1 or min(fractions) <= 0 or averaged != target:
            raise ArithmeticError("stack endpoint fractions failed")
    isotropic = np.eye(6, dtype=int)*Fraction(1)
    cyclic = isotropic.copy()
    cyclic[:3, :3] = np.array([[2, -1, 0], [-1, 1, 1], [0, 1, 3]])*Fraction(1, 2)
    off_corner = isotropic.copy()
    off_corner[:3, :3] += np.array([[1, 1, 1], [1, 1, 1], [1, 1, -8]])*Fraction(1, 20)
    off_corner[3, 3] += Fraction(3, 20)
    off_corner[4, 4] += Fraction(3, 20)
    if hill_shear_stack(cyclic, False)["attainable"] or hill_shear_stack(off_corner, True)["attainable"]:
        raise ArithmeticError("a single stack cannot realize either off-corner shear example")
    # With n=(1,1,0), xx-yy and yz+zx both have this linear factor.
    first = np.array([1, -1, 0, 0, 0, 0])
    second = np.array([0, 0, 0, 1, 1, 0])
    reuss = isotropic+(np.outer(first, first)-np.outer(second, second))*Fraction(1, 8)
    # The two spatial output matrices for the Voigt example both annihilate n.
    transverse = np.array([0, 0, 0, 1, -1, 0])
    zz = np.array([0, 0, 1, 0, 0, 0])
    voigt = isotropic+(np.outer(zz, transverse)+np.outer(transverse, zz))*Fraction(1, 8)
    for tensor, side in ((reuss, True), (voigt, False)):
        corner = hill_shear_stack(tensor, side)
        if (corner.get("material_normal") != ["1", "1", "0"] or corner["bulk_and_shear"] != ["1/3", "1/2"]
                or corner["minimum_orientations"] != 2):
            raise ArithmeticError("corner normal, pair or orientation count failed")
    for side in (True, False):
        # Put a trace-free 2-by-2 block and a nonorthogonal coupling in the
        # permitted wave space. The resulting 3-by-3 operator has nonzero cubic trace.
        contrast = np.zeros((6, 6), dtype=int)
        if side:
            contrast[2, 3] = contrast[3, 2] = 1
            contrast[3, 3], contrast[4, 4] = 1, -1
        else:
            contrast[0, 0], contrast[1, 1], contrast[5, 5] = 3, -1, -2
            contrast[0, 1] = contrast[1, 0] = -1
        material = isotropic + contrast*Fraction(1, 8)
        corner = hill_shear_stack(material, side)
        if (corner.get("minimum_orientations") != 3 or corner["azimuth_count"] != 3
                or hill_shear_stack(inverse(material), not side)["attainable"]):
            raise ArithmeticError("three-orientation corner classification failed")
    return {"cubic_benchmark_has_isotropic_stack": False, "attainable_cubic": cubic,
            "two_level_cubic_benchmark": two_level_cubic(),
            "rectangle_smallest_normalized_control_weight": str(min(margins)),
            "bulk_interval_at_shear_13_over_20": interval["bulk_interval"]}


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
