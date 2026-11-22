"""Constructive bulk-shear bounds for the positive three-dimensional phases in RESULTS.md."""

import sympy as sp

from verify_bounds import Q, TENSORS, matrix_laminate, phase_energy


GRAM = sp.diag(1, 1, 1, 2, 2, 2)
IDENTITY = sp.Matrix([1, 1, 1, 0, 0, 0])
AXES = tuple(sp.eye(3)[:, j] for j in range(3))


def coordinates(tensor):
    return sp.Matrix([tensor[0, 0], tensor[1, 1], tensor[2, 2],
                      tensor[0, 1], tensor[0, 2], tensor[1, 2]])


def layer(first, second, fraction_first, normal):
    """Rank-one laminate of stiffness energy matrices in Cartesian strain coordinates."""
    jumps = sp.Matrix.hstack(*(coordinates((e*normal.T + normal*e.T)/2) for e in AXES))
    difference = first - second
    mean = fraction_first*first + (1 - fraction_first)*second
    acoustic = jumps.T * ((1 - fraction_first)*first + fraction_first*second) * jumps
    traction = difference*jumps
    return mean - fraction_first*(1 - fraction_first)*traction*acoustic.inv()*traction.T


def shear_trials(stiffness, bulk):
    """Uniform stress and strain bounds for isotropic aggregates of this grain."""
    assert stiffness*IDENTITY == 3*bulk*IDENTITY
    compliance = stiffness.inv()
    reuss = 5/(2*(sp.trace(GRAM*compliance) - 1/(3*bulk)))
    voigt = (sp.trace(GRAM.inv()*stiffness) - 3*bulk)/10
    return reuss, voigt


def rotation(axis, cosine, sine):
    result = sp.eye(3)
    j, k = (axis + 1) % 3, (axis + 2) % 3
    result[j, j] = result[k, k] = cosine
    result[j, k], result[k, j] = -sine, sine
    return result


def rotate(stiffness, orientation):
    change = sp.Matrix.hstack(*(coordinates(orientation.T*e*orientation) for e in TENSORS))
    return change.T*stiffness*change


def voigt_bulk_grain():
    """Equal proportions and the bulk modulus 10/7 under uniform dilation."""
    stiff = phase_energy(2, 2, True)[:6, :6]
    soft = phase_energy(1, 1, True)[:6, :6]
    cx, cy, cz = (layer(stiff, soft, Q(1, 2), n) for n in AXES)
    x, y, z = AXES
    first = layer(cx, cy, Q(1, 3), z)
    second = layer(cx, cz, Q(1, 3), y)
    grain = layer(first, second, Q(1, 2), x)
    # Rotate about y, z, x in order, laminating equally with the old grain.
    for axis, normal in ((1, x), (2, x - y), (0, z)):
        other = rotate(grain, rotation(axis, Q(3, 5), Q(4, 5)))
        grain = layer(grain, other, Q(1, 2), normal)
    return grain


def coated_channel(matrix, core, fraction_core, green):
    difference = core - matrix
    return matrix + fraction_core*difference/(1 + (1 - fraction_core)*green*difference)


def cubic_coating(matrix, core, fraction_core, axis_weight):
    """Isotropic matrix and aligned cubic core, returning bulk and both cubic shears."""
    k, m = matrix
    longitudinal = k + 4*m/3
    contrast = 1/m - 1/longitudinal
    diagonal = 2/(3*m) - 2*contrast*axis_weight/3
    off_diagonal = 2/(3*m) - 4*contrast*(1 - axis_weight)/9
    return (coated_channel(k, core[0], fraction_core, 1/longitudinal),
            coated_channel(m, core[1], fraction_core, diagonal),
            coated_channel(m, core[2], fraction_core, off_diagonal))


def cubic_trials(bulk, diagonal, off_diagonal):
    """One attainable shear is at least high_trial, and one is at most low_trial."""
    a, b = diagonal, off_diagonal
    high_trial = 5/(1/a + 2/b + 4/(a + b))
    longitudinal = bulk + a/3 + (a + b)/2
    low_trial = (2*a + 3*b)/5 - (a - b)**2*(1/longitudinal + 2/(a + b))/20
    return low_trial, high_trial


def cubic_voigt(diagonal, off_diagonal):
    """Greatest shear of isotropic rotation aggregates of a cubic grain."""
    return (2*diagonal + 3*off_diagonal)/5


def nested_band(x, fraction):
    """Every shear between the endpoints occurs at bulk H_f(2,1;x)."""
    # Preserve the arithmetic of the fraction, either exact rational or float.
    soft = 1 + 0*fraction
    stiff = 2*soft
    lower_candidates, upper_candidates = [], []
    for outer in (soft, stiff):
        inner = 3*soft - outer
        t = ((1/(outer + x) - 1/(outer + 4*soft/3))
             / (1/(outer + 8*soft/3) - 1/(outer + 4*soft/3)))
        if outer == stiff:
            inner_core = fraction*(1 - t)
            outer_core = (1 - fraction)/(1 - inner_core)
        else:
            inner_core = (1 - fraction)*t
            outer_core = fraction/(1 - inner_core)
        for u, v in ((0, 1), (1, 0), (0, 0), (1, 1), (2*soft/5, 2*soft/5)):
            core = cubic_coating((inner, inner), (outer, outer, outer), inner_core, u)
            grain = cubic_coating((outer, outer), core, outer_core, v)
            lower_candidates.append(cubic_trials(*grain)[0])
            upper_candidates.append(cubic_voigt(grain[1], grain[2]))
    return min(lower_candidates), max(upper_candidates)


def connect(first, second, bulk):
    """Attained shear at bulk for an isotropic laminate with the first pair as matrix."""
    k, m = first
    shift = 4*m/3
    fraction_second = (1/(bulk + shift) - 1/(k + shift))/(1/(second[0] + shift) - 1/(k + shift))
    return matrix_laminate(first, second, fraction_second)[1]


def half_fraction_band(x):
    one = 1 + 0*x
    lower, upper = nested_band(x, one/2)
    bulk = 3*one/2 - one/(6 + 4*x)
    middle = (10*one/7, 705581*one/500000)
    if x <= 2:
        end = (24*one/17, 123*one/88)
    else:
        end_bulk = 36*one/25
        end = (end_bulk, cubic_trials(end_bulk, 19*one/13, 7*one/5)[0])
    # The two-concentration grain at the lower bulk is checked independently
    # in verify_spatial_concentration_layers.py.
    left = (24*one/17, 729962014968027*one/521291601527540)
    right = (36*one/25, 87*one/61)
    upper = max(upper, connect(left, right, bulk), connect(right, left, bulk))
    return min(lower, connect(end, middle, bulk)), upper


def verify_cubic_coating():
    # Directly assemble the sequential layers for two anisotropic choices of weights.
    # Axis normals and body diagonals need no normalization in the layer formula.
    diagonals = [sp.Matrix([1, j, k]) for j in (-1, 1) for k in (-1, 1)]
    matrix = (Q(5), Q(3))
    core = (Q(2), Q(1), Q(3, 2))
    matrix_energy = phase_energy(*matrix, True)[:6, :6]

    def stiffness(grain):
        k, a, b = grain
        return phase_energy(k, a, True)[:6, :6] + sp.diag(0, 0, 0, *[4*(b - a)]*3)

    fraction = Q(2, 5)
    for u in (Q(1), Q(1, 4)):
        grain = stiffness(core)
        remaining = sp.S.One
        for n, weight in [*((axis, u/3) for axis in AXES),
                          *((diag, (1 - u)/4) for diag in diagonals)]:
            new_remaining = remaining - (1 - fraction)*weight
            grain = layer(grain, matrix_energy, new_remaining/remaining, n)
            remaining = new_remaining
        assert remaining == fraction
        assert grain == stiffness(cubic_coating(matrix, core, fraction, u))


def verify_constructions():
    verify_cubic_coating()
    # Direct contraction of the cube's two orientations checks both scalar trial formulas.
    bulk, a, b = Q(24, 17), Q(23, 16), Q(11, 8)
    isotropic = phase_energy(bulk, a, True)[:6, :6]
    cubic = isotropic + sp.diag(0, 0, 0, 4*(b - a), 4*(b - a), 4*(b - a))
    rotated = rotate(cubic, rotation(2, sp.sqrt(2)/2, sp.sqrt(2)/2))
    low, high = cubic_trials(bulk, a, b)
    assert shear_trials(layer(cubic, rotated, Q(1, 2), AXES[0]), bulk)[1] == low
    assert shear_trials(layer(cubic, rotated, Q(1, 2), AXES[2]), bulk)[0] == high
    # Both a constrained stress construction and the strain construction preserve hydrostatic loading.
    stiff = phase_energy(2, 2, True)[:6, :6]
    soft = phase_energy(1, 1, True)[:6, :6]
    x, y, z = AXES
    cx, cy, cz = (layer(stiff, soft, Q(1, 2), n) for n in AXES)
    assert (IDENTITY.T*cz*IDENTITY)[0]/9 == Q(10, 7)
    assert 1/(IDENTITY.T*cz.inv()*IDENTITY)[0] == Q(84, 59)
    grain = layer(layer(cx, cy, Q(1, 3), x + y),
                  layer(cx, cz, Q(1, 3), x + z), Q(1, 2), y + z)
    assert shear_trials(grain, Q(84, 59))[0] > Q(141123, 100000)
    target = Q(705581, 500000)
    assert shear_trials(voigt_bulk_grain(), Q(10, 7))[1] < target
    core = cubic_coating((Q(1), Q(1)), (Q(2), Q(2), Q(2)), Q(5, 24), Q(1))
    assert cubic_coating((Q(2), Q(2)), core, Q(12, 19), Q(0)) == (Q(10, 7), Q(262, 185), Q(262, 185))
    assert Q(12, 19)*Q(5, 24) + Q(7, 19) == Q(1, 2)
    assert nested_band(Q(2), Q(1, 2))[1] > target
    expected = (
        (Q(123, 88), Q(729962014968027, 521291601527540)),
        (Q(2260046137689, 1605954508664), Q(480773, 340525)),
        (target, Q(262, 185)),
        (Q(14095649, 9895665), Q(87, 61)),
    )
    for x, endpoints in zip((Q(4, 3), Q(16, 9), Q(2), Q(8, 3)), expected):
        lower, upper = half_fraction_band(x)
        bulk = Q(3, 2) - 1/(6 + 4*x)
        print(f"Bulk {bulk} admits [{lower}, {upper}]  ({float(lower):.9f}, {float(upper):.9f}).")
        assert (lower, upper) == endpoints and lower < upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_constructions()
