"""Exact rational formulas for isotropic two-phase conductivity responses in 3D.

Phase 1 has conductivity z and volume fraction f; phase 0 has conductivity 1.
Everything is evaluated with fractions.Fraction, so every comparison is exact.
"""
from fractions import Fraction as Fr


def hs_pair(f, z):
    """The two singly coated sphere responses at contrast z.

    g1: phase-1 core, unit shell.   g2: unit core, phase-1 shell.
    For z > 1 these are the Hashin-Shtrikman lower and upper bounds, for z < 1 the order is reversed.
    """
    q = 1 - f
    h = z - 1
    g1 = 1 + 3 * f * h / (3 + q * h)
    g2 = z - 3 * q * z * h / (3 + (3 - f) * h)
    return g1, g2


def xi(z):
    """xi(z) = a1(z)/a2(z) = (2(z + 1/z) + 5)/9."""
    return (z + 2) * (2 * z + 1) / (9 * z)


def p_transform(f, z, s):
    """P_z(s) = B/a2, B = (qz+f+2)/((q+2)z+f) * (s-g1)/(g2-s); strictly increasing in s on (g1, g2) for z > 1."""
    q = 1 - f
    g1, g2 = hs_pair(f, z)
    return (2 * z + 1) * (q * z + f + 2) * (s - g1) / (3 * ((q + 2) * z + f) * (g2 - s))


def p_inverse(f, z, p):
    """The conductivity s with P_z(s) = p."""
    q = 1 - f
    b = 3 * p / (2 * z + 1)
    return q + f * z - f * q * (z - 1) ** 2 * (1 + b) / (q * z + f + 2 + ((q + 2) * z + f) * b)


def coat(shell, core, core_share):
    """Coated-sphere (equivalently three-direction coated laminate) response C_shell^p(core)."""
    return shell + 3 * core_share * shell * (core - shell) / (3 * shell + (1 - core_share) * (core - shell))


def multicoated(z, phases, volumes):
    """Response of a ball with concentric regions listed from the centre outwards.

    phases[i] is 0 (conductivity 1) or 1 (conductivity z); volumes[i] are the volume shares (sum 1).
    """
    assert len(phases) == len(volumes) and sum(volumes) == 1 and all(v >= 0 for v in volumes)
    cond = lambda ph: z if ph == 1 else Fr(1)
    k, filled = cond(phases[0]), volumes[0]
    for ph, v in zip(phases[1:], volumes[1:]):
        if v == 0:
            continue
        if filled == 0:
            k, filled = cond(ph), v
            continue
        k = coat(cond(ph), k, filled / (filled + v))
        filled += v
    return k


def affine_ball_volumes(f, a, b):
    """Volumes (unit core, z shell, unit shell, z shell) of the ball whose transform is P = a + b*xi exactly."""
    q = 1 - f
    d1 = (1 + b) ** 2 + a * f
    d2 = q + b
    return (a * f * q / d1, f * q / d2, (1 + b) ** 2 * q / d1, b * f / d2)


def frac(x):
    """Parse '3/7', '0.125', 2, Fraction(...) into a Fraction."""
    return x if isinstance(x, Fr) else Fr(str(x))
