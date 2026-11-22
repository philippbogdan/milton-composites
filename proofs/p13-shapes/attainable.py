"""Evaluate the attainable pairs in CONSTRUCTIONS.md using NumPy.

Read one JSON object from stdin. 'stiffness' is a positive-definite Kelvin
matrix in order 11,22,33,23,31,12. Optional 'normals' are material-frame
three-vectors, 'weights' are their relative probabilities, and 'bulk' selects
a prescribed bulk modulus in the Hill interval. For a crystal given in its
cubic axes, 'cubic_steps' runs the finite laminate construction of its sharp
upper shear endpoint. Outputs are floating point.
An even 'orientation_divisions' evaluates the finite-orientation bounds
(149) and, when an interior bulk is specified, (152).
Soft-mode preparations and trial layer normals give an included shear interval
both for the full projection and at a prescribed bulk. The Reuss and Voigt
bulk preparations give a common interval over the full Hill range when
their attained shear intervals overlap.
"""

import json
import sys
from pathlib import Path

import numpy as np

from axis_texture import optimal_beta
from cubic_contrast import eigenvalue_bounds


BASIS = np.zeros((6, 3, 3))
for i, (j, k) in enumerate(((0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1))):
    BASIS[i, j, k] = BASIS[i, k, j] = 1.0 if j == k else 1.0 / np.sqrt(2.0)

E = np.array([1, 1, 1, 0, 0, 0]) / np.sqrt(3.0)
J = np.outer(E, E)
D = np.eye(6) - J
T_INVERSE = D - J / 2
DIAGONAL_DEV = np.diag([1, 1, 1, 0, 0, 0]) - J
OFF_DIAGONAL = D - DIAGONAL_DEV
DEV_BASIS = np.column_stack((np.array([1, -1, 0, 0, 0, 0])/np.sqrt(2),
                             np.array([1, 1, -2, 0, 0, 0])/np.sqrt(6), *np.eye(6)[3:]))

# Columns give the two inputs, layer normal, and fraction of the second input.
# Inputs 0 to 3 are the crystal and its three 45-degree rotations.
CUBIC_LAYERS = ((0, 1, 1, 1, 16), (0, 3, 0, 1, 22), (4, 2, 0, 4, 35),
                (1, 6, 1, 7, 26), (5, 7, 2, 2, 13), (8, 3, 0, 10, 19))
CUBIC_LOWER_NUMERATOR = 128211849
CUBIC_LOWER_DENOMINATOR = 400000000


def symmetric(matrix):
    return (matrix + matrix.T) / 2


def kelvin_rotation(rotation):
    rotated_basis = rotation @ BASIS @ rotation.T
    return np.einsum("aij,bij->ab", BASIS, rotated_basis)


def quaternion_rotation(q):
    """Rotation from a scalar-first quaternion, also valid for rational inputs."""
    w, x, y, z = q
    norm = w*w + x*x + y*y + z*z
    return np.array([
        [norm - 2*(y*y + z*z), 2*(x*y - w*z), 2*(x*z + w*y)],
        [2*(x*y + w*z), norm - 2*(x*x + z*z), 2*(y*z - w*x)],
        [2*(x*z - w*y), 2*(y*z + w*x), norm - 2*(x*x + y*y)],
    ]) / norm


def cubic_geometry(filename="cubic_laminate.json"):
    with Path(__file__).with_name(filename).open() as source:
        return json.load(source)


def laminate_geometry(material, stages, rotate, mix):
    """Apply the specified rotations and layers to the previous stage's tensor."""
    for stage in stages:
        stack = [rotate(material, q) for q in stage["quaternions"]]
        for i, j, nx, ny, nz, numerator, denominator in stage["layers"]:
            stack.append(mix(stack[i], stack[j], (nx, ny, nz), numerator, denominator))
        material = stack[-1]
    return material


def normalize_normals(values):
    normals = np.asarray(values, dtype=float)
    if normals.ndim != 2 or normals.shape[1] != 3 or len(normals) == 0:
        raise ValueError("normals must be a nonempty list of three-vectors")
    scales = np.max(np.abs(normals), axis=1)
    if not np.all(np.isfinite(scales)) or np.any(scales == 0):
        raise ValueError("each normal must be finite and nonzero")
    normals = normals / scales[:, None]
    return normals / np.linalg.norm(normals, axis=1)[:, None]


def laminate(first, second, fraction, normal):
    """Equation (G), with fraction of the second phase and a unit normal."""
    lift = BASIS @ normal
    contrast = (second - first) @ lift
    acoustic = lift.T @ ((1 - fraction) * second + fraction * first) @ lift
    correction = contrast @ np.linalg.solve(acoustic, contrast.T)
    return symmetric((1 - fraction) * first + fraction * second
                     - fraction * (1 - fraction) * correction)


def swap_axes(stiffness, first_axis, second_axis):
    """Rotate a copy by a half turn about the bisector of the two axes."""
    diagonal = (first_axis + second_axis) / np.sqrt(2.0)
    rotation = 2 * np.outer(diagonal, diagonal) - np.eye(3)
    kelvin = kelvin_rotation(rotation)
    return symmetric(kelvin @ stiffness @ kelvin.T)


def cubic_laminate(stiffness, steps, scale, schedule="constant"):
    """Iterate the two-level laminate used in (I), in the original cubic axes."""
    if isinstance(steps, bool) or not isinstance(steps, int) or steps < 2:
        raise ValueError("cubic_steps must be an integer of at least 2")
    if schedule not in ("constant", "linear"):
        raise ValueError("cubic_schedule must be constant or linear")
    hydro = E @ stiffness @ E
    diagonal = np.sum(DIAGONAL_DEV * stiffness) / 2
    off_diagonal = np.sum(OFF_DIAGONAL * stiffness) / 3
    aligned = hydro * J + diagonal * DIAGONAL_DEV + off_diagonal * OFF_DIAGONAL
    if not np.allclose(stiffness, aligned, rtol=0, atol=5e-14):
        raise ValueError("cubic_steps requires a cubic stiffness in its cubic axes")
    shear_eigenvalue = (2 * diagonal + 3 * off_diagonal) / 5
    target = hydro * J + shear_eigenvalue * D
    axes = np.eye(3)
    rotations = []
    for axis in axes:
        skew = np.cross(axis, axes).T
        rotation = np.eye(3) + skew / np.sqrt(2) + (1 - 1 / np.sqrt(2)) * (skew @ skew)
        rotations.append(kelvin_rotation(rotation))
    directions = normalize_normals([[1, 0, 0], [1, 1, 0], [1, 1, 1]])
    direct = [moduli(coefficients(stiffness, n))[1] for n in directions]
    rotated = rotations[2] @ stiffness @ rotations[2].T
    seed = laminate(stiffness, rotated, 0.5, axes[0])
    seeded_shear = moduli(coefficients(seed, axes[2]))[1]
    stack = [stiffness] + [q @ stiffness @ q.T for q in rotations]
    for i, j, axis, numerator, denominator in CUBIC_LAYERS:
        stack.append(laminate(stack[i], stack[j], numerator / denominator, axes[axis]))
    stack_shear = moduli(coefficients(stack[-1], axes[2]))[1]
    def rotate(material, quaternion):
        r = kelvin_rotation(quaternion_rotation(quaternion))
        return r @ material @ r.T

    def mix(left, right, normal, num, den):
        return laminate(left, right, num / den, normal / np.linalg.norm(normal))

    trees = ([cubic_geometry()], cubic_geometry("cubic_refined.json")["stages"])
    tree_shears = [moduli(coefficients(laminate_geometry(stiffness, g, rotate, mix), axes[2]))[1]
                   for g in trees]

    # Solve (10a) for the smallest permitted compliance gap.
    c = min(diagonal, off_diagonal)
    u = c * (hydro - c) / (hydro + 2 * c)
    transverse = np.array([1 / 5, 3 / 14, 2 / 7, 1 / 2, 1])
    axial = np.array([12 / 35, 2 / 7, 1 / 7, 0, 0])
    g = np.min(c * transverse + u * axial)
    forcing = 6 * g * (1 / diagonal - 1 / off_diagonal)**2 / 25
    gap = 2 * forcing / (1 + np.sqrt(max(0.0, 1 - 4 * c * forcing)))
    mean_compliance = (2 / diagonal + 3 / off_diagonal) / 5
    lower_bound = 1 / (2 * (mean_compliance - gap))
    # The two polarization comparisons in (37) and the reference translation.
    contrast_lower, contrast_upper = eigenvalue_bounds(hydro, diagonal, off_diagonal)
    comparison = min(hydro, diagonal, 2 * off_diagonal)
    lower_bound = max(lower_bound, contrast_lower / 2,
                      comparison * CUBIC_LOWER_NUMERATOR / CUBIC_LOWER_DENOMINATOR)
    upper_bound = min(*direct, seeded_shear, stack_shear, *tree_shears, contrast_upper / 2)
    if upper_bound < lower_bound:
        if lower_bound - upper_bound > 128 * np.finfo(float).eps * lower_bound:
            raise ValueError("insufficient precision for the cubic minimum bracket")
        upper_bound = lower_bound
    constant_fraction = 6 * np.log(steps) / (5 * steps)
    current = stiffness
    for j in range(steps):
        fraction = constant_fraction if schedule == "constant" else 6 / (5 * (steps+1-j))
        fine = [laminate(current, kelvin @ current @ kelvin.T, fraction, axis)
                for kelvin, axis in zip(rotations, axes)]
        first_two = laminate(fine[0], fine[1], 0.5, axes[2])
        current = laminate(first_two, fine[2], 1 / 3, axes[2])
    result = {
        "limit_pair": [float(hydro * scale / 3), float(shear_eigenvalue * scale / 2)],
        "minimum_shear_bracket": [float(lower_bound * scale), float(upper_bound * scale)],
        "direct_shear_interval": [float(min(direct) * scale), float(max(direct) * scale)],
        "finite_kelvin_stiffness": (current * scale).tolist(),
        "operator_error_from_limit": float(np.linalg.norm(current - target, ord=2) * scale),
    }
    if schedule == "constant":
        result["fine_layer_fraction"] = float(constant_fraction)
    else:
        low, high = min(hydro, diagonal, off_diagonal), max(hydro, diagonal, off_diagonal)
        remainder = np.linalg.norm(stiffness-target, ord=2)/(steps+1)
        loss = high*36*(diagonal-off_diagonal)**2/(25*low**2)*steps/(steps+1)**2
        result.update(cubic_schedule="linear", first_fine_fraction=6/(5*(steps+1)),
                      last_fine_fraction=3/5, operator_error_bound_145=float(scale*(remainder+loss)))
    return result


def bulk_endpoint(stiffness, *, reuss):
    hydrostatic = stiffness @ E
    roundoff = 32*np.finfo(float).eps*np.linalg.norm(stiffness, ord=2)
    if np.linalg.norm(hydrostatic-(E @ hydrostatic)*E) <= roundoff:
        return stiffness
    response = np.linalg.solve(stiffness, E) if reuss else hydrostatic
    values, axes = np.linalg.eigh(np.einsum("a,aij->ij", response, BASIS))
    spread = values[2] - values[0]
    if spread <= 32 * np.finfo(float).eps * np.max(np.abs(values)):
        return stiffness
    low, middle, high = axes.T
    fraction = (np.mean(values) - values[0]) / spread
    first_normal = (low + high) / np.sqrt(2.0) if reuss else middle
    first = laminate(stiffness, swap_axes(stiffness, low, high), fraction, first_normal)
    second_normal = (middle + high) / np.sqrt(2.0) if reuss else low
    return laminate(first, swap_axes(first, middle, high), 0.5, second_normal)


def seed_at_bulk(stiffness, target, bounds):
    """Produce a laminate with hydrostatic eigenvalue 3*target."""
    lower, upper = bounds
    # Hydrostatic row sums can cancel at the scale of the largest shear stiffness.
    tolerance = 64 * np.finfo(float).eps * np.linalg.norm(stiffness, ord=2)
    if not np.isfinite(target) or target <= 0 or target < lower - tolerance or target > upper + tolerance:
        raise ValueError("requested bulk modulus lies outside the Hill interval")
    if target <= lower + tolerance:
        return bulk_endpoint(stiffness, reuss=True)
    if target >= upper - tolerance:
        return bulk_endpoint(stiffness, reuss=False)
    a = bulk_endpoint(stiffness, reuss=True)
    b = bulk_endpoint(stiffness, reuss=False)
    normal = np.array([1, 0, 0])
    lo, hi = 0.0, 1.0
    # The residual has opposite signs at the bracket ends. Continuity suffices.
    for _ in range(60):
        fraction = (lo + hi) / 2
        mixture = laminate(a, b, fraction, normal)
        if E @ mixture @ E < 3 * target:
            lo = fraction
        else:
            hi = fraction
    return bulk_endpoint(mixture, reuss=False)


def coefficients(stiffness, normal, *, optimize_axis=False):
    """Return the rows (z, ell, q) of (E) for the two load spaces."""
    lift = BASIS @ normal
    gamma = lift @ np.linalg.solve(lift.T @ stiffness @ lift, lift.T)
    residual = np.eye(6) - gamma @ stiffness
    remainder = residual.T @ stiffness @ residual
    ell = 2 * (E @ gamma @ stiffness @ E) - 1
    rows = np.array([[E @ remainder @ E, ell, E @ gamma @ E],
                     [np.sum(D * remainder), -ell, np.sum(D * gamma)]])
    if optimize_axis:
        # The four-angle stack agrees on both axial quadratics. Its planar
        # block alone can be softened to (34), holding the bulk row fixed.
        axial = np.einsum("aij,i,j->a", BASIS, normal, normal)
        plane_trace = (np.sqrt(3)*E - axial)/np.sqrt(2)
        transverse = np.eye(3)[np.argmin(abs(normal))]
        first = transverse - (transverse @ normal)*normal
        first /= np.linalg.norm(first)
        last = np.cross(normal, first)
        planar = np.array([np.outer(first, first) - np.outer(last, last),
                           np.outer(first, last) + np.outer(last, first)]) / np.sqrt(2)
        planar = np.einsum("aij,bij->ab", planar, BASIS)
        mixed = np.sqrt(2) * np.array([first, last]) @ lift.T
        d, o = np.linalg.eigvalsh(planar @ remainder @ planar.T)
        h0 = axial @ gamma @ axial
        q = 1/h0
        y = 2/np.trace(mixed @ gamma @ mixed.T)
        coupling = q*(axial @ gamma @ stiffness @ plane_trace)/np.sqrt(2)
        p = plane_trace @ remainder @ plane_trace + 2*coupling**2/q
        beta, _ = optimal_beta(p, q, coupling, y, d, o)
        rows[1, 0] -= ((o-d)/(np.sqrt(o-beta) + np.sqrt(d-beta)))**2
    return rows


def moduli(rows):
    z, ell, q = np.moveaxis(rows, -1, 0)
    if np.any(z <= 0) or np.any(q <= 0):
        raise ValueError("insufficient numerical precision for the positive quadratic root")
    total = np.hypot(ell, 2 * np.sqrt(q * z)) + np.abs(ell)
    return np.where(ell >= 0, total / (2 * q), 2 * z / total) / [3, 2]


def direct_shear_slice(rows, bulk):
    """Find both extrema over these material normals at fixed hydrostatic root."""
    a = 3 * bulk
    z, ell, q = rows[:, 0, :].T
    h = z + ell * a - q * a**2
    tol = 16 * np.finfo(float).eps * (z + np.abs(ell * a) + q * a**2)
    singles = moduli(rows[np.abs(h) <= tol])[:, 1]
    lo, hi = singles.min(initial=np.inf), singles.max(initial=-np.inf)
    positive = np.flatnonzero(h > tol)
    if positive.size:
        for i in np.flatnonzero(h < -tol):
            fraction = (-h[i] / (h[positive] - h[i]))[:, None, None]
            mixed = (1 - fraction) * rows[i] + fraction * rows[positive]
            shears = moduli(mixed)[:, 1]
            lo, hi = min(lo, shears.min()), max(hi, shears.max())
    return np.array([lo, hi]) if lo <= hi else None


def cubic_comparison_shear(stiffness, frames):
    """Attainable lower estimate on maximum shear from a cubic comparison in (172)."""
    factor = np.linalg.cholesky(stiffness)
    shear = 0.0
    for frame in frames:
        fields = np.linalg.solve(factor, frame @ DEV_BASIS)
        shear = max(shear, (4/np.sum(fields[:, :2]**2)+9/np.sum(fields[:, 2:]**2))/10)
    return shear


def cubic_comparison_at_every_bulk(crystal, frames):
    """Upper bound on minimum shear and lower bound on maximum shear from (198)."""
    hydro = E @ crystal @ E
    minimum_upper = np.inf
    for frame in frames:
        modes = frame @ DEV_BASIS
        energies = np.sum(modes*(crystal @ modes), axis=0)
        diagonal, off_diagonal = np.mean(energies[:2]), np.mean(energies[2:])
        minimum_upper = min(minimum_upper, eigenvalue_bounds(hydro, diagonal, off_diagonal)[1]/2)
    return minimum_upper, cubic_comparison_shear(crystal, frames)


def hill_side_shears(crystal, normals, frames):
    intervals = []
    for reuss in (True, False):
        host = bulk_endpoint(crystal, reuss=reuss)
        lower = min(moduli(coefficients(host, n, optimize_axis=True))[1] for n in normals)
        upper = max(moduli(coefficients(host, n))[1] for n in normals)
        intervals.append((lower, max(upper, cubic_comparison_shear(host, frames))))
    return np.array(intervals)


def interpolated_shear_slice(points, bulk, tolerance):
    """Both host choices in (25) for known isotropic pairs bracketing the bulk."""
    shears = [m for k, m in points if abs(bulk-k) <= tolerance]
    for host_bulk, host_shear in points:
        p, q = 3*host_bulk, 2*host_shear
        for core_bulk, core_shear in points:
            if not min(host_bulk, core_bulk) < bulk < max(host_bulk, core_bulk):
                continue
            fraction = (bulk-host_bulk)/(core_bulk-host_bulk)*(3*core_bulk+2*q)/(3*bulk+2*q)
            gap = 2*(core_shear-host_shear)
            translated = (2/5)*(1/q+1/(p+2*q))*gap
            # A positive weighted average remains accurate close to a soft endpoint.
            host_weight = (1-fraction)*(1+translated)
            shears.append((host_weight*host_shear+fraction*core_shear)/(host_weight+fraction))
    return np.array([min(shears), max(shears)]) if shears else None


def flow_shear_slice(crystal, normals, controls, target, bulk_bounds, *, side_shears=None):
    """Shear intervals in (68) at a prescribed bulk, starting on the two Hill bulk sides."""
    if side_shears is None:
        side_shears = hill_side_shears(crystal, normals, [np.eye(6)])
    roots = moduli(controls)*[3, 2]
    z, _, q = np.moveaxis(controls, -1, 0)
    negative = -z/(q*roots)
    rates = q*(roots-negative)/[1, 5]
    shear_values = []
    for side, start_bulk in zip(side_shears, bulk_bounds):
        start = 3*start_bulk
        host_shears = 2*side
        if target == start:
            shear_values.extend(host_shears/2)
        for (a, b), (a_neg, b_neg), (rate_a, rate_b) in zip(roots, negative, rates):
            if target == a:
                shear_values.append(b/2)
            if not min(start, a) < target < max(start, a):
                continue
            u = ((target-a)/(start-a))*((start-a_neg)/(target-a_neg))
            v = np.clip(u, 0, 1)**(rate_b/rate_a)
            # Invert the shear cross-ratio as a positive average of host and root.
            host_weight = v*(b-b_neg)
            root_weight = (1-v)*(host_shears-b_neg)
            shears = (host_weight*host_shears+root_weight*b)/(host_weight+root_weight)
            shear_values.extend(shears/2)
    if shear_values:
        return np.array([min(shear_values), max(shear_values)])
    return None


def singular_mode(first, second):
    """Find a unit pure shear in the span of two orthonormal traceless eigenstrains."""
    left, right = first, second
    if np.linalg.det(left) < 0:
        left = -left
    if np.linalg.det(right) > 0:
        right = -right
    for _ in range(54):
        mid = (left+right)/2
        if np.linalg.det(mid) > 0:
            left = mid
        else:
            right = mid
    return mid/np.linalg.norm(mid)


def soft_mode_pair(stiffness, mode, *, stress):
    """Construct (159) or (165) and return the accompanying bulk and shear."""
    values, axes = np.linalg.eigh(mode)
    other = 0 if values[1] >= 0 else 2
    left, right = axes[:, 1], axes[:, other]
    fraction = values[1]/(values[1]-values[other]) if values[1] != 0 else 0
    normal = axes[:, 2-other] if stress else (left+right)/np.sqrt(2)
    seed = laminate(stiffness, swap_axes(stiffness, left, right), fraction, normal)
    return pure_shear_pair(seed, axes[:, 0], axes[:, 1], axes[:, 2], stress=stress)


def pure_shear_pair(seed, negative, null, positive, *, stress):
    if stress:
        return moduli(coefficients(seed, null))

    u = (positive+negative)/np.sqrt(2)
    v = (positive-negative)/np.sqrt(2)
    frame = np.column_stack((u, v, np.cross(u, v)))
    x, y, z = np.eye(3)
    variants = []
    for first, second in ((x, y), (x, z), (y, z)):
        lab = np.column_stack((first, second, np.cross(first, second)))
        rotation = kelvin_rotation(lab @ frame.T)
        variants.append(symmetric(rotation @ seed @ rotation.T))
    upper = laminate(variants[0], variants[1], 2/3, x)
    lower = laminate(variants[0], variants[2], 2/3, y)
    prepared = laminate(upper, lower, 1/2, z)
    return moduli(coefficients(prepared, np.ones(3)/np.sqrt(3)))


def prepare_diagonal_load(stiffness, values, axes, target, *, stress):
    """Realize a diagonal load by the two eigenvalue averages of (169)."""
    lab = np.eye(3)
    slots = np.argsort(target)[::-1]
    first = 0 if target[slots[0]] <= values[1] else 1
    order = [first, first+1, 2 if first == 0 else 0]
    rotation = kelvin_rotation(lab[:, slots] @ axes[:, order].T)
    seed = symmetric(rotation @ stiffness @ rotation.T)
    loads = np.empty(3)
    loads[slots] = values[order]
    for i, j, unused in (slots, np.roll(slots, -1)):
        denominator = loads[j]-loads[i]
        if denominator != 0:
            fraction = np.clip((target[i]-loads[i])/denominator, 0, 1)
            normal = lab[unused] if stress else (lab[i]+lab[j])/np.sqrt(2)
            seed = laminate(seed, swap_axes(seed, lab[i], lab[j]), fraction, normal)
            change = fraction*denominator
            loads[i] += change
            loads[j] -= change
    return seed


def mixed_mode_pair(stiffness, values, axes, target, *, stress):
    """Use two eigenvalue averages and one signed loading in (169) or (170)."""
    lab = np.eye(3)
    seed = prepare_diagonal_load(stiffness, values, axes, target, stress=stress)
    seed = laminate(seed, swap_axes(seed, lab[1], lab[2]), 1/2, lab[0])
    return pure_shear_pair(seed, lab[2], lab[0], lab[1], stress=stress)


def reuss_side_soft_shear(crystal, compliance):
    """Construct (174) on the sharp Reuss bulk side of a varying-bulk crystal."""
    response = compliance @ E
    bulk = 1/(3*(E @ response))
    marker = response/(np.sqrt(3)*(E @ response))-E/np.sqrt(3)
    gap = marker @ crystal @ marker
    values, axes = np.linalg.eigh(np.einsum("a,aij->ij", marker, BASIS))
    extremes = values[[0, 2]]
    left, right = 1.5*extremes
    # The minimum of the two concave quadratic denominators is concave.
    for _ in range(64):
        trace = (left+right)/2
        denominators = (extremes+trace/3)*(extremes-2*trace/3)
        j = np.argmin(denominators)
        energy = bulk*trace**2+gap*(1-trace)**2
        slope = 2*(bulk*trace-gap*(1-trace))*denominators[j]+energy*(extremes[j]/3+4*trace/9)
        if slope < 0:
            left = trace
        else:
            right = trace
    trace = (left+right)/2
    amplitude2 = np.min((extremes+trace/3)*(extremes-2*trace/3))
    amplitude = np.sqrt(amplitude2)
    target = np.array([[trace, amplitude, 0], [amplitude, 0, 0], [0, 0, 0]])
    targets, frame = np.linalg.eigh(target)
    seed = prepare_diagonal_load(crystal, values+trace/3, axes, targets, stress=False)
    rotation = kelvin_rotation(frame)
    seed = symmetric(rotation @ seed @ rotation.T)
    x, y, z = np.eye(3)
    flip = kelvin_rotation(np.diag([1, -1, -1]))
    seed = laminate(seed, flip @ seed @ flip.T, 1/2, x)
    seed = laminate(seed, swap_axes(seed, x, y), 2/3, (x+y)/np.sqrt(2))
    seed = laminate(seed, swap_axes(seed, y, z), 1/2, (y+z)/np.sqrt(2))
    tangent = (y-z)/np.sqrt(2)
    pair = pure_shear_pair(seed, (x-tangent)/np.sqrt(2), (y+z)/np.sqrt(2),
                           (x+tangent)/np.sqrt(2), stress=False)
    energy = bulk*trace**2+gap*(1-trace)**2
    return pair, 6*energy/amplitude2


def voigt_side_soft_shear(crystal):
    """Choose the trace in (175) and realize its bound at the sharp Voigt bulk."""
    from numpy.polynomial import Polynomial

    response = crystal @ E
    marker = response-(E @ response)*E
    marker /= np.linalg.norm(marker)
    values, axes = np.linalg.eigh(np.einsum("a,aij->ij", marker, BASIS))
    bulk = E @ response / 3
    best_trace = -(marker @ response)/(np.sqrt(3)*bulk)
    soft = marker+best_trace*E/np.sqrt(3)
    base_energy = soft @ crystal @ soft
    energy = Polynomial([base_energy])+bulk*Polynomial([-best_trace, 1])**2
    determinant = Polynomial.fromroots(-3*values)/27
    numerator = Polynomial([0, 1])*energy
    stationary = (numerator.deriv()*determinant-numerator*determinant.deriv()).roots()
    trials = [best_trace, *(-3*values), *(1.5*values)]
    trials.extend(root.real for root in stationary if abs(root.imag) < 1e-9)
    for sign in (-1, 1):
        ordered = np.sort(sign*values)
        start = max(1.5*ordered[1], -3*ordered[1])
        trials.append(sign*(start+1.5*ordered[2])/2)
    best = None
    for trace in trials:
        if trace == 0:
            continue
        spectrum = values+trace/3
        width2 = -np.prod(spectrum)/trace
        tangent2 = -np.prod(trace-spectrum)/trace
        if width2 <= 0 or tangent2 < -64*np.finfo(float).eps*max(1., width2):
            continue
        bound = 3*(base_energy+bulk*(trace-best_trace)**2)/width2
        if best is None or bound < best[0]:
            best = (bound, trace, np.sqrt(width2), np.sqrt(max(0., tangent2)/2))
    if best is None:
        return None
    bound, trace, width, tangent = best
    target = np.array([[trace, tangent, tangent], [tangent, width, 0], [tangent, 0, -width]])
    frame = np.linalg.eigh(target)[1]
    rotation = kelvin_rotation(frame @ axes.T)
    seed = symmetric(rotation @ crystal @ rotation.T)
    x, y, z = np.eye(3)
    exchange = kelvin_rotation(-np.eye(3)[:, [0, 2, 1]])
    seed = laminate(seed, exchange @ seed @ exchange.T, 1/2, x)
    flip = kelvin_rotation(np.diag([1, -1, -1]))
    seed = laminate(seed, flip @ seed @ flip.T, 1/2, (y-z)/np.sqrt(2))
    pair = pure_shear_pair(seed, z, x, y, stress=False)
    return pair, bound


def best_mixed_mode(material, cost_limit, *, stress):
    """Find a full-tensor eigenmode improving the pure-shear preparation cost."""
    eigenvalues, vectors = np.linalg.eigh(material)
    modes = np.einsum("ak,aij->kij", vectors, BASIS)
    choice = None
    tol = 32*np.finfo(float).eps
    for energy, mode in zip(eigenvalues, modes):
        values, axes = np.linalg.eigh(mode)
        trace = sum(values)
        if abs(trace) <= tol:
            continue
        low, high = values[0], values[2]
        if stress:
            if low > tol or high < -tol:
                continue
            width = min(trace/2-low, high-trace/2)
            target = np.array([0, trace/2+width, trace/2-width])
        else:
            if trace < low-tol or trace > high+tol:
                continue
            width = min(-low, high)
            target = np.array([trace, width, -width])
        if width > tol and energy < 2*width**2*cost_limit:
            cost_limit = energy/(2*width**2)
            choice = (values, axes, target)
    return cost_limit, choice


def rank_one_min_normal(hydro, soft, hard, spatial_values, axes):
    """Normal minimizing the direct layer root for the rank-one comparison (168)."""
    g = 3*soft/(hydro+2*soft)
    q = 2+2*g/3
    relative_gap = (hard-soft)/hard
    u, v = spatial_values[2], -spatial_values[0]

    def projection_ratio(t):
        mixed = 3+(q-1)*t
        return mixed/(2*mixed-g*(3+2*t))

    # At t=1 the maximum penalty exceeds one since uv >= 1/3.
    left, right = 0.0, 1.0
    for _ in range(54):
        t = (left+right)/2
        penalty = t*(3+(q-1)*t)*(2*u*v+projection_ratio(t)*(u-v)**2)
        if relative_gap*(1-penalty) > (soft/hard)*(5+q*t)*t:
            left = t
        else:
            right = t
    high_weight = np.clip((v+projection_ratio((left+right)/2)*(u-v))/(u+v), 0, 1)
    return np.sqrt(high_weight)*axes[:, 2]+np.sqrt(1-high_weight)*axes[:, 0]


def soft_mode_bound(stiffness, material, *, stress):
    """Return the spectral bound, a prepared pair and trial layer normals."""
    values, vectors = np.linalg.eigh(DEV_BASIS.T @ material @ DEV_BASIS)
    tensors = np.einsum("ak,aij->kij", DEV_BASIS @ vectors, BASIS)
    commutator = tensors[3] @ tensors[4] - tensors[4] @ tensors[3]
    spin_one_fraction = 2*np.sum(commutator**2)/5
    determinant_mean = (4*spin_one_fraction/15 + (1-spin_one_fraction)/35 if stress else
                        spin_one_fraction/15 + 4*(1-spin_one_fraction)/35)
    three_modes = values[2]*(1+4/(5*determinant_mean))
    last_values, last_axes = np.linalg.eigh(tensors[4])
    overlap = (last_values[2]-last_values[0])**2/2
    gap = (values[4]-values[3])/values[4]
    ratio = values[3]/values[4]
    linear = 5*ratio+3*gap*overlap
    quadratic = 2*ratio+gap*overlap
    four_modes = values[3]*(1+2*gap/(linear+np.hypot(linear, 2*np.sqrt(gap*quadratic))))
    normal = last_axes[:, 1] if stress else (last_axes[:, 0]+last_axes[:, 2])/np.sqrt(2)
    normals = [normal]
    if not stress:
        normals.extend((rank_one_min_normal(E @ stiffness @ E, values[3], values[4],
                                            last_values, last_axes), last_axes[:, 1]))

    pure = singular_mode(tensors[0], tensors[1])
    pure_kelvin = np.einsum("aij,ij->a", BASIS, pure)
    candidates = np.concatenate((tensors, pure[None]))
    spectra = np.linalg.eigvalsh(candidates)
    extreme = np.minimum(-spectra[:, 0], spectra[:, 2])
    costs = np.append(values, pure_kelvin @ material @ pure_kelvin)/(2*extreme**2)
    best = np.argmin(costs)
    cost, mixed = best_mixed_mode(material, costs[best], stress=stress)
    one_mode = np.sqrt(cost*sum(values)) if stress else 12*cost
    pair = (soft_mode_pair(stiffness, candidates[best], stress=stress) if mixed is None
            else mixed_mode_pair(stiffness, *mixed, stress=stress))
    return min(three_modes, four_modes, one_mode), pair, normals


def soft_shear_bounds(stiffness, compliance, scale):
    min_stiffness_upper, low_pair, strain_normals = soft_mode_bound(stiffness, stiffness, stress=False)
    min_compliance_upper, high_pair, stress_normals = soft_mode_bound(stiffness, compliance, stress=True)
    normals = strain_normals+stress_normals
    angles = 2*np.pi*np.arange(7)/7
    for height in np.polynomial.legendre.leggauss(4)[0]:
        radius = np.sqrt(1-height**2)
        normals.extend(np.column_stack((radius*np.cos(angles), radius*np.sin(angles),
                                        np.full_like(angles, height))))
    pairs = [low_pair, high_pair] + [moduli(coefficients(stiffness, n)) for n in normals]
    pairs = np.asarray(pairs)*scale
    return {"minimum_shear_upper": float(scale*min_stiffness_upper/2),
            "maximum_shear_lower": float(scale/(2*min_compliance_upper)),
            "attained_low_shear_pair": pairs[np.argmin(pairs[:, 1])].tolist(),
            "attained_high_shear_pair": pairs[np.argmax(pairs[:, 1])].tolist()}


def orientation_grid_bounds(crystal, compliance, divisions, scale, bulk, bulk_bounds):
    """Bounds for the whole isotropic region and an optional exact-bulk slice."""
    if isinstance(divisions, bool) or not isinstance(divisions, int) or divisions < 2 or divisions % 2:
        raise ValueError("orientation_divisions must be an even integer of at least 2")
    low, high = np.linalg.eigvalsh(crystal)[[0, -1]]
    spacing = 2*np.pi/divisions

    def anisotropy(matrix, spectral_width):
        average = (E @ matrix @ E)*J + (np.sum(D*matrix)/5)*D
        return min(np.linalg.norm(matrix-average, ord=2), spectral_width/2)

    stiffness_contrast = anisotropy(crystal, high-low)/low
    compliance_contrast = high*anisotropy(compliance, (high-low)/(high*low))
    grain_stiffness_error = 6*spacing**2*stiffness_contrast
    grain_compliance_error = 6*spacing**2*compliance_contrast
    stiffness_error = grain_stiffness_error*min(1, stiffness_contrast*(2+stiffness_contrast))
    compliance_error = grain_compliance_error*min(1, compliance_contrast*(2+compliance_contrast))
    result = {
        "orientation_count_upper": 60*divisions**2*(divisions//2+1),
        "relative_stiffness_error_parameter": float(stiffness_error),
        "relative_compliance_error_parameter": float(compliance_error),
        "both_moduli_ratio_interval": [float(1/(1+compliance_error)), float(1+stiffness_error)],
        "single_grain_ratio_interval": [float(1/(1+grain_compliance_error)), float(1+grain_stiffness_error)],
    }
    if bulk is not None:
        interior_distance = 3*min(bulk-bulk_bounds[0], bulk_bounds[1]-bulk)
        error = high*max(stiffness_error, compliance_error)
        if error < interior_distance:
            slice_error = error*(1+(high/low)**2*(high-low)/(interior_distance-error))
            result["shear_error_at_prescribed_bulk_upper"] = float(scale*slice_error/2)
    return result


def evaluate(problem):
    crystal = np.asarray(problem["stiffness"], dtype=float)
    if crystal.shape != (6, 6) or not np.all(np.isfinite(crystal)):
        raise ValueError("stiffness must be a finite 6 by 6 Kelvin matrix")
    scale = np.max(np.abs(crystal))
    if scale == 0:
        raise ValueError("stiffness must be positive definite")
    crystal = crystal / scale
    if not np.allclose(crystal, crystal.T, rtol=0, atol=1e-13):
        raise ValueError("stiffness must be symmetric")
    crystal = symmetric(crystal)
    factor = np.linalg.cholesky(crystal)
    compliance = np.linalg.solve(crystal, np.eye(6))
    bulk_bounds = np.array([1 / (3 * (E @ compliance @ E)), E @ crystal @ E / 3])
    shear_bounds = np.array([5 / (2 * np.sum(D * compliance)), np.sum(D * crystal) / 10])
    spectrum = np.linalg.eigvalsh(factor.T @ T_INVERSE @ factor)
    if not (spectrum[0] < 0 < spectrum[1]):
        raise ValueError("insufficient numerical precision for the translation spectrum")

    normals = normalize_normals(problem.get("normals", np.eye(3)))
    weights = np.asarray(problem.get("weights", np.ones(len(normals))), dtype=float)
    if (weights.shape != (len(normals),) or not np.all(np.isfinite(weights))
            or np.any(weights < 0) or np.max(weights) <= 0):
        raise ValueError("weights must be finite, nonnegative and have positive total")
    weights = weights / np.max(weights)
    weights = weights / np.sum(weights)
    seed = crystal
    if "bulk" in problem:
        seed = seed_at_bulk(crystal, float(problem["bulk"]) / scale, bulk_bounds)
    rows = np.array([coefficients(seed, n) for n in normals])
    pairs = np.array([moduli(row) for row in rows]) * scale
    weighted_pair = moduli(np.tensordot(weights, rows, axes=1)) * scale
    refined = np.array([coefficients(seed, n, optimize_axis=True) for n in normals])
    refined_pair = moduli(np.tensordot(weights, refined, axes=1)) * scale
    result = {
        "hill_bulk_interval": (bulk_bounds * scale).tolist(),
        "hill_shear_interval": (shear_bounds * scale).tolist(),
        "translation_shear_interval": (spectrum[[1, -1]] * scale / 2).tolist(),
        "attainable_pairs_by_normal": pairs.tolist(),
        "attainable_pair_with_weights": weighted_pair.tolist(),
        "axis_texture_pair_with_weights": refined_pair.tolist(),
    }
    seed_compliance = compliance if seed is crystal else np.linalg.solve(seed, np.eye(6))
    soft = soft_shear_bounds(seed, seed_compliance, scale)
    result["soft_mode_bounds"] = soft
    frames = [np.eye(6)]
    for material in (crystal, compliance):
        hydro_response = np.einsum("a,aij->ij", material @ E, BASIS)
        frames.append(kelvin_rotation(np.linalg.eigh(hydro_response)[1]))
    for q in problem.get("comparison_quaternions", []):
        q = np.asarray(q, dtype=float)
        if q.shape != (4,) or not np.all(np.isfinite(q)) or np.max(np.abs(q)) == 0:
            raise ValueError("comparison_quaternions must contain nonzero finite scalar-first four-vectors")
        frames.append(kelvin_rotation(quaternion_rotation(q/np.max(np.abs(q)))))
    cubic_shear = scale*cubic_comparison_shear(seed, frames)
    result["cubic_comparison_lower_bound_on_maximum_shear"] = float(cubic_shear)
    lo = min(moduli(refined)[:, 1].min()*scale, soft["attained_low_shear_pair"][1])
    hi = max(pairs[:, 1].max(), soft["attained_high_shear_pair"][1], cubic_shear)
    side_shears = hill_side_shears(crystal, normals, frames)
    minimum_upper, maximum_lower = cubic_comparison_at_every_bulk(crystal, frames)
    side_shears[:, 0] = np.minimum(side_shears[:, 0], minimum_upper)
    side_shears[:, 1] = np.maximum(side_shears[:, 1], maximum_lower)
    result["cubic_comparisons_at_every_hill_bulk"] = {
        "minimum_shear_upper": float(scale*minimum_upper),
        "maximum_shear_lower": float(scale*maximum_lower),
    }
    hydro = crystal @ E
    varying_bulk = np.linalg.norm(hydro-(E @ hydro)*E) > 32*np.finfo(float).eps*np.linalg.norm(crystal, ord=2)
    if varying_bulk:
        constructions = (reuss_side_soft_shear(crystal, compliance), voigt_side_soft_shear(crystal))
        side_results = {}
        for j, (name, construction) in enumerate(zip(("reuss", "voigt"), constructions)):
            if construction is not None:
                pair, bound = construction
                side_shears[j, 0] = min(side_shears[j, 0], pair[1])
                side_shears[j, 1] = max(side_shears[j, 1], pair[1])
                side_results[name] = {"attained_pair": (scale*pair).tolist(),
                                      "minimum_shear_upper": float(scale*bound)}
        result["soft_shear_at_hill_bulk_sides"] = side_results
        common = np.array([max(side_shears[:, 0]), min(side_shears[:, 1])])
        if common[0] <= common[1]:
            result["attainable_shear_interval_at_every_hill_bulk"] = (scale*common).tolist()
    if "bulk" in problem:
        result["achieved_bulk"] = float(E @ seed @ E * scale / 3)
        original_rows = rows if seed is crystal else np.array([coefficients(crystal, n) for n in normals])
        target = float(problem["bulk"]) / scale
        direct = direct_shear_slice(original_rows, target)
        if direct is not None:
            direct *= scale
            result["direct_shear_interval_at_bulk"] = direct.tolist()
            lo, hi = min(lo, direct[0]), max(hi, direct[1])
            original_refined = refined if seed is crystal else np.array(
                [coefficients(crystal, n, optimize_axis=True) for n in normals])
            refined_slice = direct_shear_slice(original_refined, target)
            lo = min(lo, refined_slice[0]*scale)
        weighted_rows = np.tensordot(weights, original_rows, axes=1)
        controls = np.concatenate((original_rows, weighted_rows[None]))
        flow = flow_shear_slice(crystal, normals, controls, 3*target, bulk_bounds, side_shears=side_shears)
        if flow is not None:
            flow *= scale
            result["flow_shear_interval_at_bulk"] = flow.tolist()
            lo, hi = min(lo, flow[0]), max(hi, flow[1])
        original_soft = soft if seed is crystal else soft_shear_bounds(crystal, compliance, scale)
        points = [np.array(original_soft[name])/scale
                  for name in ("attained_low_shear_pair", "attained_high_shear_pair")]
        points.extend((k, m) for k, side in zip(bulk_bounds, side_shears) for m in side)
        tolerance = 64*np.finfo(float).eps*np.linalg.norm(crystal, ord=2)
        interpolated = interpolated_shear_slice(points, target, tolerance)
        if interpolated is not None:
            interpolated *= scale
            result["interpolated_shear_interval_at_bulk"] = interpolated.tolist()
            lo, hi = min(lo, interpolated[0]), max(hi, interpolated[1])
        result["attainable_shear_interval_at_bulk"] = [float(lo), float(hi)]
    else:
        lo, hi = min(lo, scale*min(side_shears[:, 0])), max(hi, scale*max(side_shears[:, 1]))
        result["attainable_shear_projection_interval"] = [float(lo), float(hi)]
    if "cubic_steps" in problem:
        result["cubic_voigt_construction"] = cubic_laminate(crystal, problem["cubic_steps"], scale,
                                                           problem.get("cubic_schedule", "constant"))
    if "orientation_divisions" in problem:
        prescribed_bulk = float(problem["bulk"])/scale if "bulk" in problem else None
        result["orientation_grid"] = orientation_grid_bounds(
            crystal, compliance, problem["orientation_divisions"], scale, prescribed_bulk, bulk_bounds)
    return result


def check_soft_mode_examples():
    """Check fixed bulk, rank-one endpoints and the high-contrast rectangles."""
    rotation = quaternion_rotation(np.array([1, 2, -3, 5]))
    axial = rotation @ np.diag([-1, -1, 2]) @ rotation.T / np.sqrt(6)
    h = np.einsum("aij,ij->a", BASIS, axial)
    crystal = np.eye(6)+9999*np.outer(h, h)
    free = evaluate({"stiffness": crystal})
    fixed = evaluate({"stiffness": crystal, "bulk": 1/3})
    bounds = fixed["soft_mode_bounds"]
    if (not np.allclose(fixed["attainable_shear_interval_at_bulk"],
                        free["attainable_shear_projection_interval"], rtol=1e-9)
            or bounds["attained_high_shear_pair"][1] < np.sqrt(10000/15)/2
            or not np.isclose(bounds["attained_high_shear_pair"][0], 1/3)):
        raise ArithmeticError("fixed-bulk soft-mode preparation failed")

    pure = rotation @ np.diag([-1, 0, 1]) @ rotation.T / np.sqrt(2)
    h = np.einsum("aij,ij->a", BASIS, pure)
    gap = 23/3
    crystal = np.eye(6)+gap*np.outer(h, h)
    values, axes = np.linalg.eigh(pure)
    n = rank_one_min_normal(1, 1, 1+gap, values, axes)
    minimum = 2*moduli(coefficients(crystal, n))[1]-1
    maximum = moduli(coefficients(crystal, axes[:, 1]))[1]
    if not (np.isclose((8/3+5*gap/3)*minimum**2+(5+3*gap)*minimum, gap)
            and np.isclose(maximum, 1)):
        raise ArithmeticError("rank-one direct shear endpoints failed")

    delta = 1/1000
    mixed = rotation @ np.diag([-1, 1, 2]) @ rotation.T / np.sqrt(6)
    h = np.einsum("aij,ij->a", BASIS, mixed)
    crystal = delta*np.outer(h, h)+(np.eye(6)-np.outer(h, h))/delta
    voigt = (7/delta+2*delta)/27
    for bulk, lower in ((27*delta, 63*delta), (1., 63*delta), (voigt, 18*delta)):
        example = evaluate({"stiffness": crystal, "bulk": bulk})
        lo, hi = example["attainable_shear_interval_at_bulk"]
        if lo > lower*(1+1e-8) or hi < 117/(310*delta)*(1-1e-8):
            raise ArithmeticError("high-contrast prescribed-bulk rectangle failed")
    if example["attainable_shear_interval_at_every_hill_bulk"][0] > 11.23:
        raise ArithmeticError("critical Reuss-side shear bound failed")
    strict = rotation @ np.diag([-2, 1, 3]) @ rotation.T / np.sqrt(14)
    h = np.einsum("aij,ij->a", BASIS, strict)
    crystal = delta*np.outer(h, h)+(np.eye(6)-np.outer(h, h))/delta
    example = evaluate({"stiffness": crystal})
    expected = [7*delta/(2+19*delta**2), (19/delta+2*delta)/63]
    lo, hi = example["attainable_shear_interval_at_every_hill_bulk"]
    if lo > 28*delta or hi < 3/(10*delta):
        raise ArithmeticError("full Hill interval rectangle failed")
    for name, k, bound in zip(("reuss", "voigt"), expected, (28*delta, 14*delta)):
        side = example["soft_shear_at_hill_bulk_sides"][name]
        if (not np.isclose(side["attained_pair"][0], k, rtol=1e-8)
                or side["minimum_shear_upper"] > bound*(1+1e-8)
                or side["attained_pair"][1] > side["minimum_shear_upper"]*(1+1e-8)):
            raise ArithmeticError("signed layer bound on the sharp bulk side failed")
    return example


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            output = check_soft_mode_examples()
        else:
            output = evaluate(json.load(sys.stdin))
        print(json.dumps(output, indent=2, allow_nan=False))
    except (KeyError, TypeError, ValueError, ArithmeticError, np.linalg.LinAlgError) as error:
        sys.exit(f"Invalid input or numerical failure: {error}")
