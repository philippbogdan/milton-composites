"""Exact Hill shear tests for three cyclic orientations and their realizing layers.

Use a rational Kelvin stiffness and an optional rational proper order-three
rotation (default cycles the coordinate axes). The two material conventions
are checked separately. A pair of orthogonal traceless spatial matrices under
longitudinal_marker and transverse_marker selects the wave construction instead.
"""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, ROOT2, TRACE, anisotropy, spectral_upper, spatial, traces
from rank_one_sides import rotate, wave
from shear_faces import evaluate as cyclic_intervals


T = sp.symbols("t", real=True)
TURN = sp.eye(3).extract((1, 2, 0), (0, 1, 2))


def rational_matrix(rows):
    return sp.Matrix([[sp.Rational(Fraction(v)) for v in row] for row in rows])


def cycle_geometry(coefficients, normal, rotation):
    """Barycentric coordinates of the core, its tail recursion and its closure."""
    center = np.ones(3)/3
    vertex = np.array([1., 0., 0.])-center
    d = np.asarray(coefficients, dtype=float)
    d = d-d.mean()
    d /= np.linalg.norm(d)
    n = normal/np.linalg.norm(normal)
    for i in range(3):
        direction = np.roll(d, i)
        axis = np.linalg.matrix_power(rotation, i)@n
        for sign in (1, -1):
            m = (2*direction+np.roll(direction, sign))/3
            successor = np.roll(m, sign)
            length, scale = np.linalg.solve(np.column_stack((direction, successor))[:2], vertex[:2])
            if abs(length) < 1e-14:
                continue
            fraction = scale/length
            if -1e-13 <= fraction <= 1+1e-13:
                turn = rotation if sign == 1 else rotation.T
                fraction = float(np.clip(fraction, 0, 1))
                result = {"tail_rotation": turn.tolist(), "insertion_normal": axis.tolist(),
                          "outer_normals": [axis.tolist(), (turn.T@axis).tolist(), (turn@axis).tolist()],
                          "outer_fractions": ["2/3", "2/3", "1/2"]}
                if fraction < 1e-13:
                    result["insertion_fraction_at_step_j"] = "1-((j-1)/j)^3"
                    result["seed_variant"] = 0
                else:
                    result["pure_insertion_fraction"] = fraction
                    result["seed_variant_fractions"] = (center+scale*m).tolist()
                return result
    raise ArithmeticError("could not fit the cyclic direction to a side of its inner triangle")


def longitudinal_layers(p, r):
    if any(m.shape != (3, 3) or m != m.T or sp.simplify(sp.trace(m)) != 0 for m in (p, r)):
        raise ValueError("both spatial markers must be symmetric traceless 3 by 3 matrices")
    if sp.simplify(sp.trace(p*r)) != 0:
        return {"joint_wave_orders_attainable": False}
    if p.is_zero_matrix:
        if r.is_zero_matrix:
            return {"joint_wave_orders_attainable": True, "layers": []}
        # Any orthogonal auxiliary marker can take the unobserved place of p.
        seed = sp.diag(1, -1, 0)
        if r*sp.trace(r*seed) == seed*sp.trace(r*r):
            seed = sp.diag(1, 1, -2)
        p = seed-r*sp.trace(r*seed)/sp.trace(r*r)
    pf = np.array((p/sp.sqrt(sp.trace(p*p))).evalf(), dtype=float)
    rf = np.array((r/sp.sqrt(sp.trace(r*r)) if not r.is_zero_matrix else r).evalf(), dtype=float)
    values, frame = np.linalg.eigh(pf)
    prelude = []
    for n in (frame[:, 0], frame[:, 1]):
        transverse = np.cross(n, rf@n)
        norm = np.linalg.norm(transverse)
        normal = transverse/norm if norm > 1e-14 else n
        prelude.append({"half_turn_axis": n.tolist(), "normal": normal.tolist(), "fraction": "1/2"})
        half_turn = 2*np.outer(n, n)-np.eye(3)
        rf = (rf+half_turn@rf@half_turn.T)/2
    perm = np.array(TURN, dtype=float)
    rotation = frame@perm@frame.T
    orbit = np.column_stack((values, perm@values, perm.T@values))
    direction = np.linalg.solve(orbit+np.ones((3, 3))/3, np.array([-1., -1., 2.]))
    return {"joint_wave_orders_attainable": True, "diagonalizing_layers": prelude,
            "variant_rotation": rotation.tolist(), "cyclic_preparation": cycle_geometry(direction, frame[:, 2], rotation)}


def real_directions(forms):
    """Common real finite zero of univariate polynomials over Q(sqrt(2))."""
    divisor = None
    for expression in forms:
        polynomial = sp.Poly(expression, T, extension=ROOT2)
        if polynomial.is_zero:
            continue
        divisor = polynomial if divisor is None else sp.gcd(divisor, polynomial)
        if divisor.degree() == 0:
            return []
    if divisor is None:
        return [sp.S.Zero]
    return divisor.sqf_part().real_roots(multiple=True)


def voigt_gram(marker, shear_only):
    loads = marker*D if shear_only else marker
    matrices = [spatial(loads.col(i)) for i in range(6)]
    return sum((m*m for m in matrices), sp.zeros(3)).applyfunc(sp.expand)


def voigt_shear_gap(f0, f1, stiffness):
    """Trace and determinant give a uniform lower bound on all shear trial losses."""
    h = (f0+2*f1)/sp.sqrt(3)
    first = voigt_gram(f0, True)
    even = first.det()
    odd = voigt_gram(h, True).det()
    middle = voigt_gram(f0+h, True).det()/8
    average, cosine = (even+odd)/2, (even-odd)/2
    sine = average-middle
    minimum = sp.simplify(average-sp.sqrt(cosine**2+sine**2))
    return sp.simplify(4*minimum/(5*spectral_upper(stiffness)*sp.trace(first)**2))


def reuss_equations(marker, h_nonzero, b_nonzero):
    b, h = traces(marker)
    if h_nonzero:
        h = spatial(h)
        scale = sp.trace(h*h).expand()
        # For the transverse traceless h, 2h^2/|h|^2 projects onto the transverse plane.
        plane = (2*h*h).applyfunc(sp.expand)
    elif b_nonzero:
        scale = b.dot(b).expand()
        plane = (scale*sp.eye(3)-spatial(marker*b)).applyfunc(sp.expand)
    else:
        return [sp.S.One], None
    normal = scale*sp.eye(3)-plane
    def equations():
        yield from (normal*normal-scale*normal)
        yield sp.trace(normal)-scale
        for i in range(6):
            yield from (plane*spatial(marker.col(i))*plane)
    return equations(), normal


def exact_preparation(coeff, rotation, axis):
    center = sp.ones(3, 1)/3
    vertex = sp.eye(3).col(0)-center
    d = sp.Matrix([*coeff, 0])
    d -= center*sum(d)
    for i in range(3):
        direction = TURN.T**i*d
        for step, turn in ((TURN.T, rotation), (TURN, rotation.T)):
            triangle = (2*direction+step*direction)/3
            matrix = sp.Matrix.hstack(direction, step*triangle)[:2, :]
            length, scale = (matrix.inv()*vertex[:2, :]).applyfunc(sp.cancel)
            if length == 0:
                continue
            fraction = sp.cancel(scale/length)
            if 0 <= fraction <= 1:
                return fraction, center+scale*triangle, turn, rotation**i*axis
    raise ArithmeticError("no admissible exact cyclic insertion fraction")


def acoustic_modulus(material, normal):
    lift = wave(normal)
    acoustic = lift.T*material*lift
    return sp.factor(1/(normal.T*acoustic.inv()*normal)[0])


def voigt_core(material, rotation, coeff, axis):
    """Arithmetic mean, hydrostatic deficit, and closing geometry in (250)."""
    f, weights, turn, n = exact_preparation(coeff, rotation, axis)
    a, b, _ = anisotropy(material)
    c = acoustic_modulus(material, n)
    if f == 0:
        gamma = c-(a+2*b)/3
        deficit = (c-2*gamma-sp.sqrt(c*(c-4*gamma)))/2
        return a*TRACE*TRACE.T/3+b*D, sp.factor(deficit), turn, n
    rotated = rotate(material, rotation)
    mean = weights[0]*material+weights[1]*rotated+weights[2]*rotate(rotated, rotation)
    other = rotate(mean, turn)
    p = acoustic_modulus(other, n)
    if f == 1:
        deficit = sp.S.Zero
    else:
        # The admissible root keeps the full core mean-3*deficit*J positive.
        gap = c-p
        base = c-f*gap
        radical = sp.sqrt(sp.factor(base**2-4*(1-f)*c*gap))
        roots = [sp.factor(p-(base+radical)/2), sp.factor(p-(base-radical)/2)]
        ceiling = 1/TRACE.dot(mean.inv()*TRACE)
        valid = [value for value in roots if 0 <= value < ceiling]
        if not valid:
            raise ArithmeticError("the core quadratic has no admissible elliptic root")
        deficit = valid[0]
    return mean, deficit, turn, n


def attained_voigt_bulk(material, rotation, coeff, axis):
    """One exact physical bulk of the cyclic construction at the Hill shear (250)."""
    mean, deficit, turn, n = voigt_core(material, rotation, coeff, axis)
    a, _, remainder = anisotropy(mean)
    if remainder.is_zero_matrix:
        return sp.factor(a/3-deficit)
    other = rotate(mean, turn)

    def close(left, right, fraction, normal):
        first, d1 = left
        second, d2 = right
        x, y = acoustic_modulus(first, normal), acoustic_modulus(second, normal)
        harmonic = 1/((1-fraction)/(x-d1)+fraction/(y-d2))
        return (1-fraction)*first+fraction*second, sp.factor((1-fraction)*x+fraction*y-harmonic)

    left = close((mean, deficit), (other, deficit), sp.Rational(2, 3), n)
    right = close((mean, deficit), (rotate(mean, turn.T), deficit), sp.Rational(2, 3), turn.T*n)
    _, final = close(left, right, sp.S.Half, turn*n)
    return sp.factor(a/3-final)


def pencil_test(f0, f1, rotation, reuss, shear_only, bulk_material=None):
    b, h = traces(f0)
    def equations(marker):
        if reuss:
            return reuss_equations(marker, not h.is_zero_matrix, not b.is_zero_matrix)
        gram = voigt_gram(marker, shear_only)
        return [gram.det()], gram
    # The omitted projective point and the original material are cheap tests.
    root = None
    for coeff, matrix in (([1, 0], f0), ([0, 1], f1)):
        current, auxiliary = equations(matrix)
        if all(sp.expand(v) == 0 for v in current):
            break
    else:
        current, auxiliary = equations(f0+T*f1)
        roots = real_directions(current)
        if not roots:
            return {"attainable": False}
        root = roots[0]
        coeff = [1, root]
    # A nonzero successful pencil has a unique normal line (65). Both matrices
    # below are positive semidefinite of rank one at the chosen real root.
    normal_line = auxiliary if reuss else auxiliary.adjugate()
    if root is not None:
        normal_line = normal_line.subs(T, root)
    pivot = max(range(3), key=lambda i: sp.N(normal_line[i, i], 35))
    axis = (normal_line.col(pivot)/normal_line[pivot, pivot]).applyfunc(sp.factor)
    scale = max(map(abs, coeff))
    coefficients = np.array([float(sp.N(sp.sympify(v)/scale)) for v in [*coeff, 0]])
    result = {"attainable": True, "pencil_coefficients": [str(v) for v in coeff],
              "wave_normal": [str(v) for v in axis],
              "layer_geometry": cycle_geometry(coefficients, np.array(axis, dtype=float).ravel(),
                                               np.array(rotation, dtype=float))}
    if bulk_material is not None:
        result["attained_bulk"] = str(attained_voigt_bulk(bulk_material, rotation, coeff, axis))
    return result


def unrestricted_tests(f, material, reuss, cyclic_success):
    """Unrestricted conclusions from the two contractions and commuting output matrices."""
    if f.is_zero_matrix:
        return {"hill_shear_attainable": True}
    columns = [spatial(f.col(i)) for i in range(6)]
    commuting = all((u*v-v*u).applyfunc(sp.expand).is_zero_matrix
                    for i, u in enumerate(columns) for v in columns[:i])
    b, h = traces(f)
    hh, bb, bh = map(sp.expand, (h.dot(h), b.dot(b), b.dot(h)))
    ff = sp.expand(f.norm()**2)
    invariant = sp.expand(ff-2*bb-hh-4*bh/3 if reuss else bh+3*hh/4)
    out = {"anisotropy_outputs_commute": commuting}
    if invariant != 0:
        out["hill_shear_attainable"] = False
        multiplier = 16 if reuss else 7
        out["five_load_trial_deficit_lower_bound"] = str(sp.factor(
            invariant**2/(48*multiplier**2*spectral_upper(material)*ff)))
    elif cyclic_success or (commuting and not reuss):
        out["hill_shear_attainable"] = True
    if not reuss:
        if invariant == 0:
            from orthorhombic_hill import common_mixed_shear
            mixed = common_mixed_shear(material)
            if mixed is not None:
                out["hill_shear_attainable"] = True
                out["mixed_shear_eigenvalue"] = str(mixed)
        bmat, hmat = spatial(b), spatial(h)
        det_h = sp.expand(hmat.det())
        simple = sp.expand(hh**3/2-27*det_h**2) != 0
        independent = sp.expand(bb*hh-bh**2) != 0
        commute = (bmat*hmat-hmat*bmat).applyfunc(sp.expand).is_zero_matrix
        if simple and "mixed_shear_eigenvalue" in out:
            out["positive_bulk_width_at_voigt_shear"] = True
        if hh and (not simple or (det_h != 0 and independent and commute)):
            out["excluded_at_every_bounded_laminate_depth"] = True
            out["excluded_for_finite_periodic_lipschitz_grains"] = True
    return out


def evaluate(problem):
    if "longitudinal_marker" in problem or "transverse_marker" in problem:
        return longitudinal_layers(*(rational_matrix(problem[key])
                                   for key in ("longitudinal_marker", "transverse_marker")))
    rotation = rational_matrix(problem["cycle_rotation"]) if "cycle_rotation" in problem else TURN
    if (rotation.shape != (3, 3) or rotation.T*rotation != sp.eye(3) or rotation.det() != 1
            or rotation == sp.eye(3) or rotation**3 != sp.eye(3)):
        raise ValueError("cycle_rotation must be a proper orthogonal matrix of order three")
    c, s = crystal_matrices(problem)
    output = {}
    for label, raw in (("voigt", c), ("reuss", s)):
        material = sp.Matrix(raw.tolist())
        a, b, f0 = anisotropy(material)
        reuss = label == "reuss"
        result = {"hill_bulk": str(1/(3*a) if reuss else a/3), "hill_shear": str(1/(2*b) if reuss else b/2)}
        f1 = rotate(f0, rotation)
        if f0.is_zero_matrix:
            result["shear"] = result["joint_corner"] = {"attainable": True, "layers": []}
        elif not (f0+f1+rotate(f1, rotation)).applyfunc(sp.expand).is_zero_matrix:
            result["shear"] = result["joint_corner"] = {"attainable": False, "cyclic_average_isotropic": False}
        else:
            bulk_material = material if not reuss and problem.get("include_bulk", False) else None
            result["shear"] = pencil_test(f0, f1, rotation, reuss, True, bulk_material)
            result["joint_corner"] = (result["shear"] if reuss or not result["shear"]["attainable"] else
                                      pencil_test(f0, f1, rotation, False, False))
            if result["shear"]["attainable"]:
                if reuss:
                    b0, h = traces(f0)
                    equations, _ = reuss_equations(f0-f1, not h.is_zero_matrix,
                                                    not b0.is_zero_matrix)
                else:
                    equations = [voigt_gram(f0-f1, True).det()]
                result["shear"]["attainable_at_finite_laminate_depth"] = all(sp.expand(v) == 0 for v in equations)
            elif not reuss and problem.get("gap_bound", False):
                result["lower_bound_on_twice_shear_gap"] = str(voigt_shear_gap(f0, f1, material))
        result["unrestricted"] = unrestricted_tests(f0, material, reuss, result["shear"]["attainable"])
        if result["shear"]["attainable"] and (reuss or f0.is_zero_matrix):
            result["shear"]["attained_bulk"] = result["hill_bulk"]
        output[label] = result
    return output


def check_wave_layers(p, r, depth):
    """Sum wrong-order wave energies on the actual layer tree, including closure."""
    geometry = longitudinal_layers(p, r)
    pair = np.array([(m/sp.sqrt(sp.trace(m*m))).evalf().tolist() for m in (p, r)], dtype=float)

    def loss(jump, n):
        axial = np.outer(n, n)-np.eye(3)/3
        off_axis = jump[0]-1.5*np.sum(jump[0]*axial)*axial
        rn = jump[1]@n
        return np.sum(off_axis**2)+2*(rn@rn)-float(rn@n)**2

    prelude = 0.
    for step in geometry["diagonalizing_layers"]:
        n = np.array(step["half_turn_axis"])
        turn = 2*np.outer(n, n)-np.eye(3)
        jump = turn@pair@turn.T-pair
        prelude += loss(jump, np.array(step["normal"]))/4
        pair += jump/2
    cycle = geometry["cyclic_preparation"]
    rotation = np.array(geometry["variant_rotation"])
    turn = np.array(cycle["tail_rotation"])
    n, n2, n3 = np.array(cycle["outer_normals"])
    if "pure_insertion_fraction" in cycle:
        weights = cycle["seed_variant_fractions"]
        mean = weights[0]*pair+weights[1]*(rotation@pair@rotation.T)+weights[2]*(rotation.T@pair@rotation)
        error = np.sum(pair**2)-np.sum(mean**2)
    else:
        mean, error = pair.copy(), 0.
    for j in range(1, depth+1):
        f = cycle.get("pure_insertion_fraction", 1-((j-1)/j)**3)
        rotated = turn@mean@turn.T
        jump = pair-rotated
        error = (1-f)*error+f*(1-f)*loss(jump, n)
        mean = rotated+f*jump
    right, left = turn@mean@turn.T, turn.T@mean@turn
    error += (loss(mean-right, n)+loss(mean-left, n2)+loss(right-left, n3))/9
    if np.linalg.norm(mean+right+left) > 1e-11:
        raise ArithmeticError("the closing triangle retained a nonzero marker mean")
    bound = (sum(v*v for v in pair.ravel())*(1-cycle["pure_insertion_fraction"])**depth
             if "pure_insertion_fraction" in cycle else 72/depth**2)
    if prelude+error > bound+1e-11:
        raise ArithmeticError("the constructed layers exceed the predicted wrong-order variance")
    return max(0., prelude+error)


def check_example():
    from attainable import kelvin_rotation, laminate
    from hill_shear_slices import J, kelvin
    from rank_one_sides import AXES, layer

    q = sp.Rational
    c = sp.diag(sp.Matrix([[13, -6, 2], [-6, 5, 4], [2, 4, 15]])/11, sp.eye(3))
    result = evaluate({"stiffness": c.tolist(), "include_bulk": True})
    shear = result["voigt"]["shear"]
    if (not shear["attainable"] or shear["attainable_at_finite_laminate_depth"] or shear["attained_bulk"] != "10282/44517"
            or result["voigt"]["joint_corner"]["attainable"] or result["reuss"]["shear"]["attainable"]
            or not result["voigt"]["unrestricted"].get("excluded_at_every_bounded_laminate_depth")
            or not result["voigt"]["unrestricted"].get("hill_shear_attainable")
            or result["reuss"]["hill_bulk"] != "37/1023" or result["voigt"]["hill_bulk"] != "1/3"):
        raise ArithmeticError("incorrect cyclic Hill tests for (245)")

    turn = kelvin_rotation(np.array(TURN, dtype=float))
    pure = np.array(c, dtype=float)
    copies = [pure, turn@pure@turn.T, turn.T@pure@turn]
    xyz = np.eye(3)
    core = laminate(laminate(copies[0], copies[1], 1/3, xyz[0]), copies[2], 1/7, xyz[1])
    for _ in range(80):
        core = laminate(turn@core@turn.T, pure, .5, xyz[2])
    aux = sp.diag(sp.Matrix([[2, -1, 0], [-1, 1, 1], [0, 1, 3]])/2, sp.eye(3))
    for reference, wanted in ((aux, q(83, 321)), (sp.eye(6)+(aux-rotate(aux, TURN))/3, (sp.sqrt(21)-1)/12)):
        attained = evaluate({"stiffness": reference.tolist(), "include_bulk": True})["voigt"]["shear"]
        if sp.simplify(sp.sympify(attained["attained_bulk"])-wanted) != 0:
            raise ArithmeticError("incorrect bulk at an endpoint of the cyclic insertion fractions")
    mean = sp.eye(6)+q(4, 11)*(aux-sp.eye(6))
    target = mean-q(3, 11)*J
    error = float(np.linalg.norm(core-np.array(target, dtype=float)))
    if error > 1e-10 or layer(rotate(target, TURN), c, q(1, 2), AXES[2]) != target:
        raise ArithmeticError("the physical core differs from its predicted limit or fixed point")

    variants = [target, rotate(target, TURN), rotate(target, TURN.T)]
    normals = [AXES[i] for i in (1, 0, 2)]
    def prepare(weights, held):
        i, j = [k for k in range(3) if k != held]
        rest = 1-weights[held]
        first = layer(variants[held], variants[i], rest, normals[j])
        second = layer(variants[held], variants[j], rest, normals[i])
        return layer(first, second, weights[j]/rest, normals[held])
    w = [q(1, 2), q(1, 3), q(1, 6)]
    bulks = []
    for i, j in ((2, 1), (1, 2)):
        effective = layer(prepare(w, i), prepare(w[::-1], j), q(1, 2), normals[1])
        a, b, remainder = anisotropy(effective)
        if not remainder.is_zero_matrix or b != 1:
            raise ArithmeticError("the full six-load solve lost isotropy or maximum shear")
        bulks.append(str(a/3))
    certificates = cyclic_intervals({"cyclic": ["8/11", 1, 0, "2/11"]})
    if bulks != certificates["three_level_bulk_interval"]:
        raise ArithmeticError("physical layer solves disagree with the harmonic recurrence")
    quadratics = []
    for row in certificates["fixed_shear_cycles"]:
        aa, bb, cc, dd = row["bulk_map"]
        quadratics.append([cc, dd-aa, -bb])
    if quadratics != [[47591231391, 17759061708, -6638020324], [939146447448, 460437351726, -156489098597]]:
        raise ArithmeticError("wrong endpoint polynomials for the repeated core laminates")

    f = sp.diag(0, 0, 0, 1, -1, 0)/3
    if not evaluate({"stiffness": (sp.eye(6)+f).inv().tolist()})["reuss"]["joint_corner"]["attainable"]:
        raise ArithmeticError("missed a transverse Reuss kernel")
    excluded = evaluate({"stiffness": (sp.eye(6)+f).tolist(), "gap_bound": True})["voigt"]
    if excluded["shear"]["attainable"] or sp.sympify(excluded["lower_bound_on_twice_shear_gap"]) <= 0:
        raise ArithmeticError("missed a strictly positive cyclic Voigt gap")
    n, v = sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, 0])
    m, d = kelvin(n*n.T), kelvin(n*v.T+v*n.T)
    g = m*d.T+d*m.T
    full = pencil_test(g, rotate(g, TURN), TURN, True, True)
    if not full["attainable"] or full["wave_normal"] != ["1", "1", "1"]:
        raise ArithmeticError("missed a fully symmetric Reuss kernel")
    spin = sp.Matrix([[q(3, 5), -q(4, 5), 0], [q(4, 5), q(3, 5), 0], [0, 0, 1]])
    rotated = rotate(c-sp.eye(6), spin)
    for reuss in (False, True):
        arbitrary = unrestricted_tests(rotated, sp.eye(6)+rotated, reuss, False)
        if not arbitrary["anisotropy_outputs_commute"] or arbitrary["hill_shear_attainable"] == reuss:
            raise ArithmeticError("the unrestricted commuting-output test depends on the frame")
    off = sp.Matrix([[0, 2, 1], [2, 0, 3], [1, 3, 0]])
    errors = [check_wave_layers(p, r+off, 300) for p, r in (
        (sp.diag(-3, -1, 4), sp.diag(5, -7, 2)), (sp.diag(1, 1, -2), sp.diag(1, -1, 0)),
        (sp.diag(-1, 0, 1), sp.diag(1, -2, 1)))]
    return {"hill_bulk_interval": ["37/1023", "1/3"], "sharp_maximum_shear": "1/2",
            "three_level_core_bulk_interval": bulks,
            "extended_bulk_endpoint_polynomials_descending": quadratics,
            "core_error_after_80_physical_layers": error, "bounded_depth_laminate_with_any_orientations": False,
            "verified_wrong_order_variances_at_depth_300": errors,
            "lower_bound_on_twice_shear_gap_for_excluded_example": excluded["lower_bound_on_twice_shear_gap"]}


if __name__ == "__main__":
    try:
        result = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
