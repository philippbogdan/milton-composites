"""Independent oblique layer and boundary checks for complementary stiff phases."""

import sympy as sp

from verify_bounds import Q
from verify_planar_zero_bulk_corner import laminate


def verify_complementary_high_bulk():
    f, g, h2, z, m, l = sp.symbols("f g h2 z m l", positive=True)
    phi, v, b = 1 - f, h2 / g, 1 - g + g * z
    A = f * m / h2 + l * (1 + f / g)
    B = -l * z
    D = (m + l * (phi - v)) / f
    F = (m + l * v + h2 * ((m + l * (1 - v)) / b**2 - 2 * l * z / b)) / f

    # At 1/T=1/(S-l)=0, the middle Schur inverse has denominator -b^2.
    # Divide the hydro-shear entry by 1/T and the deviatoric corrections by 1/T^2.
    middle = -m - l * v
    d2 = -l * z
    j00 = -h2 / middle
    j01 = -h2 * d2 / middle
    j11 = -m - l * (phi - v) - h2 * d2**2 / middle
    middle_longitudinal = -m - l * (1 - v)
    y = (middle_longitudinal - 2 * b * d2) / (-b**2)
    j22 = -m - l * v - h2 * y
    for actual, expected in [(l + f / j00, A), (j01 / j00, B),
                             (-(j11 - j01**2 / j00) / f, D), (-j22 / f, F)]:
        assert sp.factor(actual - expected) == 0

    # Direct interface energy minimization, using the original constituents at
    # finite contrast and different rates of divergence.
    for l_value, S, T in [(Q(0), 10**9, 10**7), (Q(2, 3), 10**7, 10**9)]:
        f0, g0, z0, s0, m0 = Q(2, 5), Q(3, 10), Q(3, 5), Q(4, 5), Q(3, 2)
        substitution = {f: f0, g: g0, h2: g0**2 * s0**2, z: z0, m: m0, l: l_value}
        target = sp.Matrix([[A, B, 0], [B, D, 0], [0, 0, F]]).subs(substitution)
        matrix, core = sp.diag(l_value, T, T), sp.diag(S, m0, m0)
        left = laminate(matrix, core, g0, (z0, s0))
        right = laminate(matrix, core, g0, (z0, -s0))
        grain = laminate(left, right, Q(1, 2), (1, 0))
        share = g0
        for sign in (1, -1):
            add = (1 - f0 - g0 - sign * g0 * z0) / 2
            grain = laminate(matrix, grain, add / (1 - share), (sign, 0))
            share += add
        assert share == 1 - f0 and max(map(abs, grain - target)) < Q(1, 5000)

    A0, D0, F0, B0 = sp.symbols("A0 D0 F0 B0", positive=True)
    grain = sp.Matrix([[A0, B0, 0], [B0, D0, 0], [0, 0, F0]])
    square = laminate(grain, grain.subs(B0, -B0), Q(1, 2), (0, 1))
    assert square == sp.diag(A0 - B0**2 / D0, D0 - B0**2 / (A0 + F0), F0)
    # At l=h^2=0 the (l, h^2) linear terms in the square shears fix (7).
    F = F.subs(z, sp.sqrt(1 - h2 / g**2))
    origin = {l: 0, h2: 0}
    for variable, predicted in [(l, phi / f), (h2, m / f)]:
        assert sp.factor((D + F).diff(variable).subs(origin) - predicted) == 0
    K, u = sp.symbols("K u", positive=True)
    shear = (sp.sqrt(D0 * F0 * (1 + u * D0) * (1 + u * F0)) + u * D0 * F0) / (1 + u * (D0 + F0))
    assert sp.simplify(shear.diff(D0).subs({F0: D0, u: 0})) == Q(1, 2)
    assert sp.simplify(shear.diff(u).subs({F0: D0, u: 0})) == 0
    vK = f * m / (phi * K - l)
    bound = m / f + phi * m / f * (l + m * vK) / (l + 2 * m - m * vK)
    assert sp.factor(bound.subs(l, 0) - m / f - m**2 / (2 * K - f * m / phi)) == 0
    compact = sp.cancel(bound.subs(K, 1 / u))
    assert sp.factor(compact.diff(l).subs({l: 0, u: 0}) - phi / (2 * f)) == 0
    assert sp.factor(compact.diff(u).subs({l: 0, u: 0}) - m**2 / 2) == 0
    print("Complementary stiff plane: infinite-bulk shear ray, oblique layer limits "
          "and both coefficients in the high-bulk expansion checked.")


if __name__ == "__main__":
    verify_complementary_high_bulk()
