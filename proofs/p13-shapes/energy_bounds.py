"""Compute and verify coupled energy bounds for a three-dimensional polycrystal.

Read JSON with a rational Kelvin 'stiffness' matrix and optional 'load'
coefficients [u,v] selecting the mean loading u*J+v*D. The certificate
inequalities in ENERGY_BOUNDS.md hold for every loading and every texture.
NumPy is used to find coefficients. Integer arithmetic verifies the bounds.
"""

import json
import math
import sys
from fractions import Fraction

import numpy as np

from attainable import (
    BASIS, CUBIC_LAYERS, CUBIC_LOWER_DENOMINATOR, CUBIC_LOWER_NUMERATOR, D, J,
    cubic_geometry, laminate_geometry, quaternion_rotation,
)


# Each word contracts the first four indices with the last four by summing
# every repeated letter. These twelve symmetric forms span the invariants.
WORDS = ("aabbccdd", "aabbcdcd", "aabcbcdd", "aabcbdcd", "aabcddbc",
         "ababcdcd", "abacbcdd", "abacbdcd", "abaccdbd", "abccabdd",
         "abcdabcd", "abcdacbd")
IDENTITY_FORM = WORDS.index("abcdabcd")
RAW = np.rint(BASIS * np.array([1, 1, 1, 2**0.5, 2**0.5, 2**0.5])[:, None, None]).astype(int)
METRIC = np.array([1, 1, 1, 2, 2, 2])
DEVIATORIC_WORDS = ("aabcbdcd", "aabcddbc", "ababcdcd", "abacbdcd",
                    "abaccdbd", "abcdabcd", "abcdacbd")


def doubled_forms(fields, words=WORDS):
    forms = []
    for word in words:
        matrix = np.einsum("p" + word[:4] + ",q" + word[4:] + "->pq", fields, fields)
        forms.append(matrix + matrix.T)
    return np.array(forms)


def product_fields(first, second):
    return np.einsum("aij,bkl->abijkl", first, second).reshape(-1, 3, 3, 3, 3)


def positive_integer(matrix):
    """Sylvester's criterion by fraction-free elimination with positive pivots."""
    a = [[int(v) for v in row] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                value = (pivot * a[i][j] - a[i][k] * a[k][j]) // previous
                a[i][j] = a[j][i] = value
        previous = pivot
    return True


def integer_matrix(matrix):
    denominator = math.lcm(*(v.denominator for v in matrix.flat))
    integers = [[int(v * denominator) for v in row] for row in matrix]
    return np.asarray(integers, dtype=object), denominator


def inverse(matrix):
    size = len(matrix)
    a = np.column_stack((matrix, np.eye(size, dtype=int))).astype(object) * Fraction(1)
    for k in range(size):
        if a[k, k] == 0:
            pivot = next((j for j in range(k + 1, size) if a[j, k] != 0), None)
            if pivot is None:
                raise ArithmeticError("singular rational matrix")
            a[[k, pivot]] = a[[pivot, k]]
        a[k] = a[k] / a[k, k]
        for j in range(size):
            if j != k:
                a[j] = a[j] - a[j, k] * a[k]
    return a[:, size:]


def fit_forms(local, forms, mean, active):
    """Maximize the energy of the mean subject to the material and wave inequalities."""
    q, r = np.linalg.qr(forms.reshape(len(WORDS), -1).T)
    basis = q.T.reshape(len(WORDS), 36, 36)
    objective = mean @ basis @ mean / (mean @ mean)
    wave = basis[:, active][:, :, active]
    gradients = [-basis, wave]
    # The strictly feasible starting form is a small positive identity.
    center = np.linalg.eigvalsh(local).min() / 2
    if center <= 0:
        raise np.linalg.LinAlgError("the normalized material lost precision")
    x = center * np.trace(basis, axis1=1, axis2=2)
    for mu in np.geomspace(0.08, 1e-9, 15):
        for _ in range(55):
            mats = [local - np.tensordot(x, basis, axes=1), np.tensordot(x, wave, axes=1)]
            h = [np.linalg.solve(mat, g) for mat, g in zip(mats, gradients)]
            grad = objective + mu * sum(np.trace(t, axis1=1, axis2=2) for t in h)
            hessian = mu * sum(np.einsum("aij,bji->ab", t, t) for t in h)
            direction = np.linalg.solve(hessian, grad)
            gain = grad @ direction
            if gain < 1e-13 * mu:
                break
            slopes = []
            for mat, g in zip(mats, gradients):
                ch = np.linalg.cholesky(mat)
                dm = np.tensordot(direction, g, axes=1)
                relative = np.linalg.solve(ch, np.linalg.solve(ch, dm).T)
                slopes.extend(np.linalg.eigvalsh(relative))
            slopes = np.array(slopes)
            least = np.min(slopes)
            step = min(1.0, -0.95 / least) if least < 0 else 1.0
            while step > 1e-14:
                change = step * (objective @ direction) + mu * np.sum(np.log1p(step * slopes))
                if change >= 0.01 * step * gain:
                    break
                step /= 2
            x += step * direction
            if step * np.linalg.norm(direction) < 1e-13:
                break
    return np.linalg.solve(r, x)


def fit_translation(material, load, active):
    forms = doubled_forms(product_fields(BASIS, BASIS)) / 2
    mean = (load[0] * J + load[1] * D).ravel()
    return fit_forms(np.kron(material, np.eye(6)), forms, mean, active)


def fit_mixed(hydro_material, shear_material, load, active):
    columns = np.array([np.eye(3)/np.sqrt(3), np.diag([1, -1, 0])/np.sqrt(2),
                        np.diag([1, 1, -2])/np.sqrt(6), *BASIS[3:]])
    hydro = np.diag([1, 0, 0, 0, 0, 0])
    local = np.kron(hydro_material, hydro) + np.kron(shear_material, np.eye(6) - hydro)
    mean = (load[0]*J + load[1]*D) @ np.einsum("aij,bij->ab", BASIS, columns)
    forms = doubled_forms(product_fields(BASIS, columns)) / 2
    return fit_forms(local, forms, mean.ravel(), active)


def cartesian_lower(material, eigen_floor):
    """Rational lower bound on the energy matrix in the unnormalized basis."""
    mult = 10**10 * (1 + math.ceil(1 / eigen_floor))
    root = Fraction(math.isqrt(2 * mult * mult), mult)
    lower = material.copy()
    for i in range(6):
        radius = Fraction(0)
        for j in range(6):
            if i >= 3 and j >= 3:
                lower[i, j] = 2 * material[i, j]
            elif (i >= 3) != (j >= 3):
                lower[i, j] = root * material[i, j]
                radius += abs(material[i, j]) / mult
        lower[i, i] -= radius
    return lower


def macro_matrix(coefficients):
    delta = np.eye(3, dtype=int)
    hydro = 2 * np.einsum("ij,kl->ijkl", delta, delta)
    ident = 3 * (np.einsum("ik,jl->ijkl", delta, delta) + np.einsum("il,jk->ijkl", delta, delta))
    forms = doubled_forms(np.stack((hydro, ident - hydro))).astype(object)
    return np.tensordot(coefficients, forms, axes=1) / 72


def certificate(material, reciprocal, load, rows, *, shear=None, prescribed=None):
    """Use the specified material and wave space on the hydrostatic load.

    A separate (material, reciprocal, rows) triple on shear loads gives the two
    mixed energy comparisons. Columns in that case are hydrostatic/deviatoric.
    """
    other, other_inverse, shear_rows = shear or (material, reciprocal, rows)
    scale = max(max(abs(v) for v in m.flat) for m in (material, other))
    normed = material / scale
    inverse_bound = max(sum(abs(v) for v in row) for m in (reciprocal, other_inverse) for row in m)
    eigen_floor = 1 / (scale * inverse_bound)
    if shear is None:
        raw_columns = RAW
        local_raw = np.kron(cartesian_lower(normed, eigen_floor), np.diag(METRIC))
        active = np.array([6 * i + j for i in rows for j in range(6)])
    else:
        raw_columns = np.array([np.eye(3, dtype=int), RAW[0] - RAW[2], RAW[1] - RAW[2], *RAW[3:]])
        gram = np.einsum("aij,bij->ab", raw_columns, raw_columns)
        hydro_gram = np.diag([3, 0, 0, 0, 0, 0])
        local_raw = (np.kron(cartesian_lower(normed, eigen_floor), hydro_gram)
                     + np.kron(cartesian_lower(other / scale, eigen_floor), gram - hydro_gram))
        active = np.array([6*i for i in rows] + [6*i+j for i in shear_rows for j in range(1, 6)])
    center = np.full(len(WORDS), Fraction(0), dtype=object)
    center[IDENTITY_FORM] = eigen_floor / 2
    if prescribed is None:
        try:
            hydro_material = np.asarray(normed, dtype=float)
            if shear is None:
                fitted = fit_translation(hydro_material, load, active)
            else:
                fitted = fit_mixed(hydro_material, np.asarray(other / scale, dtype=float), load, active)
            rounded = np.array([Fraction(round(float(v) * 10**9), 10**9) for v in fitted], dtype=object)
        except (ValueError, OverflowError, np.linalg.LinAlgError, FloatingPointError):
            rounded = center
        blends = (Fraction(0), *(Fraction(1, 10**j) for j in range(8, -1, -1)))
    else:
        rounded = np.array(prescribed, dtype=object) / scale
        blends = (Fraction(0),)

    forms = doubled_forms(product_fields(RAW, raw_columns)).astype(object)
    local, denom = integer_matrix(local_raw)
    for blend in blends:
        cf = (1 - blend) * rounded + blend * center
        common = math.lcm(*(v.denominator for v in cf))
        nums = np.array([int(v * common) for v in cf], dtype=object)
        twice = np.tensordot(nums, forms, axes=1)
        if not positive_integer(twice[np.ix_(active, active)]):
            continue
        if positive_integer(2 * common * local - denom * twice):
            coeff = cf * scale
            macro = macro_matrix(coeff)
            return {"coefficients": [str(v) for v in coeff],
                    "macro_matrix": [[str(v) for v in row] for row in macro],
                    "macro_matrix_float": np.asarray(macro, dtype=float).tolist(),
                    "used_identity_comparison": bool(np.all(cf == center))}
    raise ArithmeticError("the rational comparison failed verification")


def orthorhombic_cubic_eigenvalues(material):
    """Voigt-bulk cubic preparation in the supplied orthorhombic axes."""
    shear = np.diag(material)[3:]
    cross = material[0, 1]
    if (np.any(material[:3, 3:]) or np.any(material[3:, 3:] != np.diag(shear))
            or not cross == material[0, 2] == material[1, 2]):
        return None
    diagonal = np.trace(material[:3, :3])/3
    return diagonal+2*cross, diagonal-cross, 3/sum(1/v for v in shear)


def orthorhombic_corners(c, s):
    """Exact arithmetic tests for the two axis-aligned constructions in (K) and after it."""
    corners = {}
    for name, material in (("voigt", c), ("reuss", s)):
        cubic = orthorhombic_cubic_eigenvalues(material)
        if cubic is None:
            continue
        shear = np.diag(material)[3:]
        hydro, diagonal_dev, _ = cubic
        mean_shear = (np.trace(material) - hydro) / 5
        if name == "voigt" and shear[0] == shear[1] == shear[2]:
            corners[name] = [str(hydro / 3), str(mean_shear / 2)]
        if (name == "reuss" and material[0, 0] == material[1, 1] == material[2, 2]
                and sum(shear) == 3*diagonal_dev):
            corners[name] = [str(1 / (3*hydro)), str(1 / (2*mean_shear))]
    return corners


def crystal_matrices(problem):
    c = np.array([[Fraction(v) for v in row] for row in problem["stiffness"]], dtype=object)
    if c.shape != (6, 6) or not np.array_equal(c, c.T) or not positive_integer(integer_matrix(c)[0]):
        raise ValueError("stiffness must be a rational symmetric positive-definite 6 by 6 Kelvin matrix")
    return c, inverse(c)


def region_shape(c, s):
    """Classify the closed isotropic modulus region by the exact relations for elasticity."""
    z = np.array([1, 1, 1, 0, 0, 0])
    ident = np.eye(6, dtype=int)
    hydro = np.outer(z, z) * Fraction(1, 3)
    a = (z @ c @ z) / 3
    g = c @ z - a*z
    trace_dev = np.trace(c) - a
    result = {"bulk_interval": [str(1 / (z @ s @ z)), str(a / 3)]}
    cubic = orthorhombic_cubic_eigenvalues(c)
    if cubic is not None:
        hydro_value, diagonal_dev, off_diagonal = cubic
        result["voigt_bulk_cubic_eigenvalues"] = list(map(str, cubic))
        result["attained_pair_at_voigt_bulk"] = [str(hydro_value/3),
                                                 str((2*diagonal_dev+3*off_diagonal)/10)]
    if not np.any(g):
        b = trace_dev / 5
        if np.array_equal(c, a*hydro + b*(ident - hydro)):
            result.update(shape="point", dimension=0, hill_bulk_shear_dimension=0,
                          shear_interval=[str(b/2)]*2)
        else:
            result.update(shape="vertical_segment", dimension=1, hill_bulk_shear_dimension=1)
        return result

    # On the four-dimensional deviatoric space perpendicular to g, a rank-one
    # remainder forces C to have the same shear eigenvalue in every direction.
    b = (trace_dev - (g @ c @ g) / (g @ g)) / 4
    remainder = c - b*(ident - np.outer(z, z))
    column = remainder @ z
    if b > 0 and np.array_equal((z @ column)*remainder, np.outer(column, column)):
        result.update(shape="horizontal_segment", dimension=1, hill_bulk_shear_dimension=0,
                      shear_interval=[str(b/2)]*2)
    else:
        result.update(shape="closed_disk", dimension=2, hill_bulk_shear_dimension=1)
    return result


def evaluate(problem):
    c, s = crystal_matrices(problem)
    load = np.asarray(problem.get("load", [0, 1]), dtype=float)
    if load.shape != (2,) or not np.isfinite(load).all() or not np.any(load):
        raise ValueError("load must contain two finite coefficients with at least one nonzero")
    load = load / np.max(np.abs(load))
    strains, stresses = [2, 3, 4], [0, 1, 5]
    return {"contractions": list(WORDS), "strain": certificate(c, s, load, strains),
            "stress": certificate(s, c, load, stresses),
            "bulk_strain_shear_stress": certificate(c, s, load, strains, shear=(s, c, stresses)),
            "bulk_stress_shear_strain": certificate(s, c, load, stresses, shear=(c, s, strains)),
            "region_shape": region_shape(c, s),
            "attained_orthorhombic_corners": orthorhombic_corners(c, s)}


def rational_lift(normal):
    return (RAW @ normal) * np.array([Fraction(1, int(w)) for w in METRIC])[:, None]


def bounded_laminate(left, right, f, lift, side):
    """Enclose the raw strain energy matrix, resetting its denominator at each layer."""
    traction = (right - left) @ lift
    acoustic = lift.T @ ((1 - f)*right + f*left) @ lift
    mix = (1 - f)*left + f*right - f*(1 - f)*traction @ inverse(acoustic) @ traction.T
    grid = 10**12
    rounded = np.array([[round(grid*v) for v in row] for row in mix], dtype=object)
    rounded += side * 3 * np.eye(6, dtype=int)
    if side < 0 and not positive_integer(rounded):
        raise ArithmeticError("laminate lower enclosure lost positive definiteness")
    return rounded * Fraction(1, grid)


def cubic_tree_certificate(*, refined=False):
    if refined:
        stages = cubic_geometry("cubic_refined.json")["stages"]
        left, right = Fraction("0.32103542"), Fraction("0.32103544")
    else:
        stages = [cubic_geometry()]
        left, right = Fraction("0.32109542"), Fraction("0.32109544")

    def rotate(material, q):
        r = quaternion_rotation(tuple(map(Fraction, q)))
        local = r.T @ RAW @ r
        pullback = local[:, [0, 1, 2, 1, 2, 0], [0, 1, 2, 2, 0, 1]].T
        return pullback.T @ material @ pullback

    # The raw energy matrix for this reference crystal is I.
    bounds = []
    for side in (-1, 1):
        def mix(first, second, normal, num, den):
            return bounded_laminate(first, second, Fraction(num, den), rational_lift(normal), side)

        bounds.append(laminate_geometry(np.eye(6, dtype=int), stages, rotate, mix))

    lift = rational_lift([0, 0, 1])
    trace = np.array([1, 1, 1, 0, 0, 0])
    loads = np.diag([Fraction(1, int(w)) for w in METRIC]) - Fraction(1, 3)*np.outer(trace, trace)
    values = []
    for material, shear in zip(bounds, (left, right)):
        contrast = material - 2*shear*np.diag(METRIC)
        traction = contrast @ lift
        reduced = contrast - traction @ inverse(lift.T @ material @ lift) @ traction.T
        values.append(np.sum(loads * reduced))
    if values[0] <= 0 or values[1] >= 0:
        raise ArithmeticError("the tree shear is outside the stated interval")
    return {"shear_lower": str(left), "shear_upper": str(right),
            "quadratic_lower_at_left": str(values[0]), "quadratic_upper_at_right": str(values[1])}


def cubic_example():
    """Verify the rational certificates for the cubic example."""
    words = DEVIATORIC_WORDS
    nums = np.array([1605305, 261392035, -41702598, 372509328, 50044946, 217972411, -435943796])
    denominator = 10**9
    dev = np.array([RAW[0] - RAW[2], RAW[1] - RAW[2], *RAW[3:]])
    twice = np.tensordot(nums, doubled_forms(product_fields(RAW, dev), words), axes=1)
    local = np.kron(np.eye(6, dtype=int), np.einsum("aij,bij->ab", dev, dev))
    active = [5 * i + j for i in (2, 3, 4) for j in range(5)]
    if (not positive_integer(2 * denominator * local - twice)
            or not positive_integer(twice[np.ix_(active, active)])):
        raise ArithmeticError("invalid cubic translation certificate")
    by_name = dict(zip(words, map(int, nums)))
    general = np.array([Fraction(by_name.get(word, 0), denominator) for word in WORDS], dtype=object)
    lower = macro_matrix(general)[1, 1] / 10
    if lower != Fraction(CUBIC_LOWER_NUMERATOR, CUBIC_LOWER_DENOMINATOR):
        raise ArithmeticError("inconsistent reference lower bound")

    half = Fraction(1, 2)
    material = np.diag([Fraction(1)] * 3 + [half] * 3)
    stack = [material]
    for axis in range(3):
        i, j = [k for k in range(3) if k != axis]
        phase = material.copy()
        phase[i, i] = phase[j, j] = Fraction(3, 4)
        phase[i, j] = phase[j, i] = Fraction(1, 4)
        phase[3 + axis, 3 + axis] = Fraction(1)
        stack.append(phase)
    for i, j, axis, numerator, denom in CUBIC_LAYERS:
        a, b, f = stack[i], stack[j], Fraction(numerator, denom)
        opposite = (1 - f) * b + f * a
        jump = (b - a)[:, axis]
        mix = (1 - f) * a + f * b - f * (1 - f) * np.outer(jump, jump) / opposite[axis, axis]
        for k in range(3, 6):
            if k != 3 + axis:
                mix[k, k] = a[k, k] * b[k, k] / opposite[k, k]
        stack.append(mix)
    a = stack[-1]
    g = a[2, 2]
    ell = 1 - 2 / (3 * g)
    q = 2 / (3 * g) + 1 / a[3, 3] + 1 / a[4, 4]
    z = a[:3, :3].trace() + a[5, 5] - a[2, :3] @ a[2, :3] / g - 1 + 1 / (3 * g)
    upper = Fraction(32122024, 10**8)
    residual = z + ell * (2 * upper) - q * (2 * upper)**2
    if z <= 0 or q <= 0 or residual >= 0:
        raise ArithmeticError("invalid cubic laminate certificate")
    tree = cubic_tree_certificate()
    refined = cubic_tree_certificate(refined=True)
    return {"minimum_shear_lower": str(lower), "minimum_shear_upper": refined["shear_upper"],
            "six_layer_upper": str(upper), "six_layer_quadratic": str(residual),
            "laminate_tree": tree, "refined_laminate_tree": refined, "sharp_maximum_shear": "7/20"}


def mixed_example():
    """Verify fixed rational translations for the two bulk endpoints in (16a)."""
    z = np.array([1, 1, 1, 0, 0, 0])
    h = np.array([1, -1, 0, 0, 0, 0])
    c = np.eye(6, dtype=int) + Fraction(1, 3)*(np.outer(z, h) + np.outer(h, z))
    s = inverse(c)
    strain = (c, s, [2, 3, 4])
    stress = (s, c, [0, 1, 5])
    examples = [
        (strain, stress, Fraction(1, 3), 10**5,
         [46361, -102420, -47140, 160959, -58843, 71942,
          176591, -104405, -105776, -61824, 98321, -45897]),
        (stress, strain, Fraction(1), 10**6,
         [458054, -538628, -338267, 1061196, -721446, 313308,
          1049405, -577332, -352661, -439993, 733271, -412582]),
    ]
    shear_bounds = []
    for (material, reciprocal, rows), other, bulk_coordinate, denominator, nums in examples:
        coefficients = [Fraction(v, denominator) for v in nums]
        cert = certificate(material, reciprocal, None, rows, shear=other, prescribed=coefficients)
        q = np.array([[Fraction(v) for v in row] for row in cert["macro_matrix"]])
        if bulk_coordinate <= q[0, 0]:
            raise ArithmeticError("mixed example has an invalid bulk comparison")
        shear_bounds.append((q[1, 1] + q[0, 1]**2/(bulk_coordinate - q[0, 0]))/5)
    upper, lower = 1/(2*shear_bounds[0]), shear_bounds[1]/2
    if upper >= Fraction(4829, 10000) or lower <= Fraction(4536, 10000):
        raise ArithmeticError("mixed example failed its shear bounds")
    return {"shear_upper_at_reuss_bulk": str(upper), "shear_lower_at_voigt_bulk": str(lower)}


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            result = cubic_example()
            result["mixed_energy_example"] = mixed_example()
        elif sys.argv[1:] == ["--shape"]:
            result = region_shape(*crystal_matrices(json.load(sys.stdin, parse_float=Fraction)))
        else:
            result = evaluate(json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2, allow_nan=False))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or numerical failure: {error}")
