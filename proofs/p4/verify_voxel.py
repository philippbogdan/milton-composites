"""Certified primal and complementary energy bounds on a cubic periodic voxel grid."""

from fractions import Fraction as F
from itertools import product

import numpy as np


CORNERS = list(product(range(2), repeat=3))
TABLE_SCALE = 72


def derivative_integral(left, i, right, j):
    """Integral of two derivatives of trilinear shape functions on the unit cube."""
    result = F(1)
    for axis in range(3):
        a, b = left[axis], right[axis]
        if i == j == axis:
            result *= (2*a - 1)*(2*b - 1)
        elif axis == i:
            result *= F(2*a - 1, 2)
        elif axis == j:
            result *= F(2*b - 1, 2)
        else:
            result *= F(1, 3 if a == b else 6)
    return result


def local_tables(dual):
    # Entries (vector component, derivative direction, sign) of grad N or curl(N e_k).
    if dual:
        basis = [[(k, j, 1), (j, k, -1)]
                 for i in range(3) for j, k in [((i+2) % 3, (i+1) % 3)]]
    else:
        basis = [[(i, i, 1) for i in range(3)]]
    functions = [(corner, pieces) for corner in CORNERS for pieces in basis]
    linear = [sum(sign*(2*corner[i] - 1)*18 for row, i, sign in pieces if row == 0)
              for corner, pieces in functions]
    matrix = []
    for left, left_pieces in functions:
        row = []
        for right, right_pieces in functions:
            integral = sum(a*b*derivative_integral(left, i, right, j)
                           for x, i, a in left_pieces for y, j, b in right_pieces if x == y)
            scaled = TABLE_SCALE*integral
            assert int(scaled) == scaled
            row.append(int(scaled))
        matrix.append(row)
    return np.asarray(linear, dtype=np.int64), np.asarray(matrix, dtype=np.int64)


def cell_nodes(n, components):
    cells = np.arange(n**3).reshape((n, n, n))
    indices = [np.roll(cells, tuple(-v for v in corner), (0, 1, 2)).ravel()
               for corner in CORNERS]
    return np.stack([components*nodes + i for nodes in indices for i in range(components)], axis=1)


def trial_integrals(mask, contrast, dual, denominator=10000, prescribed=None):
    """Choose a periodic trial and integrate its squared norm on each phase."""
    n = len(mask)
    assert mask.shape == (n, n, n) and (contrast is None or contrast > 0)
    phase = mask.ravel()
    components = 3 if dual else 1
    ids = cell_nodes(n, components)
    linear, matrix = local_tables(dual)
    coefficient = 0 if contrast is None else (1/contrast if dual else contrast)
    weights = np.where(phase, float(coefficient), 1.)[:, None]
    dofs = components*n**3

    def scatter(values):
        return np.bincount(ids.ravel(), weights=values.ravel(), minlength=dofs)

    def stiffness(vector):
        local = np.einsum('ik,kj->ij', vector[ids], matrix)
        return scatter(weights*local)

    x = np.zeros(dofs)
    residual = -scatter(weights*linear)
    if prescribed is not None:
        fixed, values = prescribed
        x[fixed] = values[fixed]
        residual -= stiffness(x)
        residual[fixed] = 0
    direction = residual.copy()
    norm = np.sum(residual*residual)
    threshold = max(1e-22, norm*1e-18)
    for _ in range(400):
        if norm <= threshold:
            break
        action = stiffness(direction)
        if prescribed is not None:
            action[fixed] = 0
        curvature = np.sum(direction*action)
        if curvature <= 0:
            break
        step = norm/curvature
        x += step*direction
        residual -= step*action
        next_norm = np.sum(residual*residual)
        direction = residual + (next_norm/norm)*direction
        norm = next_norm

    # Dimensionless node values correspond to the physical potentials multiplied by n.
    # Only this integer quadrature and the variational principle enter the certificate.
    rounded = np.rint(x*denominator)
    assert np.all(np.isfinite(rounded)) and np.max(np.abs(rounded)) < 2**52
    values = rounded.astype(np.int64)[ids]
    bound = int(np.max(np.abs(values)))
    worst = (TABLE_SCALE*denominator**2 + 2*denominator*bound*int(abs(linear).sum())
             + bound**2*int(abs(matrix).sum()))
    assert worst < 2**63
    energy = (TABLE_SCALE*denominator**2 + 2*denominator*(values @ linear)
              + ((values @ matrix)*values).sum(axis=1))
    low = sum(map(int, energy[~phase]))
    high = sum(map(int, energy[phase]))
    if contrast is None:
        assert high == 0
    scale = TABLE_SCALE*denominator**2*n**3
    return F(low, scale), F(high, scale)


def sample_bounds(z, primal, dual):
    lower = 1/(dual[0] + dual[1]/z)
    upper = primal[0] + primal[1]*z
    assert 0 < lower <= upper
    return lower, upper


def bounds(mask, contrast):
    """Bound e1.K.e1, equal to the scalar response for cubic symmetry."""
    z = F(contrast)
    return sample_bounds(z, trial_integrals(mask, z, False), trial_integrals(mask, z, True))


def cube(n):
    assert n > 0 and n % 4 == 0
    mask = np.zeros((n, n, n), dtype=bool)
    inner = slice(n//4, 3*n//4)
    mask[inner, inner, inner] = True
    return mask


def cube_endpoint(n, dual):
    """Set the trial field or flux to zero on the cube, including its faces."""
    i, j, k = np.indices((n, n, n)) - n//2
    inside = (abs(i) <= n//4) & (abs(j) <= n//4) & (abs(k) <= n//4)
    if dual:
        values = np.stack((np.zeros_like(i), k/2, -j/2), axis=-1)
        fixed = np.broadcast_to(inside[..., None], values.shape)
    else:
        values, fixed = -i, inside
    return trial_integrals(cube(n), None, dual, prescribed=(fixed.ravel(), values.ravel()))


def coated_laminate(z):
    """Three-direction coating at fraction 1/8, then trace isotropization."""
    parameters = [F(k, 80) for k in (15, 16, 39)]
    if z is None:
        return 1 + sum(1/p for p in parameters)/24
    h = z - 1
    return 1 + sum(h/(1+p*h) for p in parameters)/24


def uniform_cube_comparison(mask, primal, dual):
    """Check the entire positive contrast axis by concavity in z and in 1/z."""
    for z in [F(2)**i for i in range(-5, 10)] + [F(4096)]:
        if z not in primal:
            primal[z] = trial_integrals(mask, z, False)
            dual[z] = trial_integrals(mask, z, True)
    upper_trials = [*primal.values(), cube_endpoint(len(mask), False)]
    lower_trials = [*dual.values(), cube_endpoint(len(mask), True)]
    grid = [F(0)] + [F(2)**i*(1+F(j, 4)) for i in range(-6, 11) for j in range(4)] + [None]
    reference = {z: coated_laminate(z) for z in grid}
    gap = F(0)
    for left, right in zip(grid, grid[1:]):
        endpoints = (left, right)
        # Each trial must cover both ends of the interval. At zero or infinity
        # the trial that is identically zero in the inclusion remains admissible.
        upper = min(
            max(a + (0 if z is None else b*z) - reference[z] for z in endpoints)
            for a, b in upper_trials if right is not None or b == 0
        )
        lower = min(
            max(reference[z] - 1/(a + (0 if z is None or not b else b/z)) for z in endpoints)
            for a, b in lower_trials if left != 0 or b == 0
        )
        gap = max(gap, upper, lower)
    assert gap < F(1, 40)
    return gap


if __name__ == "__main__":
    # Both variational principles are exact on these grid-aligned layers.
    layers = np.zeros((4, 4, 4), dtype=bool)
    layers[:2] = True
    assert bounds(layers, 3) == (F(3, 2), F(3, 2))
    assert bounds(layers.swapaxes(0, 1), 3) == (F(2), F(2))

    mask = cube(16)
    enclosures = {}
    primal, dual = {}, {}
    for z in (F(1, 32), F(1, 8), F(2), F(8), F(32)):
        primal[z] = trial_integrals(mask, z, False)
        dual[z] = trial_integrals(mask, z, True)
        low, high = sample_bounds(z, primal[z], dual[z])
        scale = 10**6
        low_out = (scale*low).__floor__()
        high_out = (scale*high).__ceil__()
        enclosures[z] = F(low_out, scale), F(high_out, scale)
        print(f"z = {z}: [{low_out}, {high_out}] / {scale}")

    x = enclosures[32][0]
    y = enclosures[F(1, 32)][0]
    residual = x*y + (x + 32*y)/33 - 2
    assert residual > F(212143, 34375000) > F(6, 1000)
    print(f"Phase-interchange residual at 32 is at least {residual}.")

    def inferred_fraction(z, ratio):
        return (ratio - 1)/((z - 1)*(1 + ratio/z))

    def fraction_interval(z, tolerance=F(0)):
        low, high = enclosures[z]
        inv_low, inv_high = enclosures[F(1, z)]
        return (inferred_fraction(z, (low - tolerance)/(inv_high + tolerance)),
                inferred_fraction(z, (high + tolerance)/(inv_low - tolerance)))

    for z, p_min, p_max in [(8, F('.0648'), F('.0674')), (32, F('.0227'), F('.0243'))]:
        p_low, p_high = fraction_interval(z)
        assert p_min < p_low <= p_high < p_max
        print(f"Any common grain fraction at {z} must lie in [{p_low}, {p_high}].")
    assert fraction_interval(8, F('.09'))[0] > F(7, 200) > fraction_interval(32, F('.09'))[1]
    print("Allowing absolute error 0.09 still leaves disjoint fraction intervals.")

    for z, (low, high) in enclosures.items():
        s = coated_laminate(z)
        assert max(high - s, s - low) < F(3, 200)
    gap = uniform_cube_comparison(mask, primal, dual)
    print(f"The three-axis laminate has uniform positive-contrast error at most {gap} < 1/40.")
