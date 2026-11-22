"""Lattice constants of the triangular lattice of unit cell area, in ball arithmetic.

Lattice  L = A (Z + Z e^{i pi/3}),  A = (2/sqrt 3)^{1/2}  (nearest neighbours at angles 0, 60, ..., 300 degrees).
Weierstrass zeta:  zeta(u) = 1/u - sum_{k>=1} G_{6k} u^{6k-1}  for |u| < A,  G_n = sum'_{l in L} l^{-n}.
G_6 from the q-expansion of the Eisenstein series at tau = e^{i pi/3}; G_{6k} from the recurrence of the Laurent
coefficients of wp (DLMF 23.9.7) with g_2 = 0.  The quasi-periods are zeta(u+l) - zeta(u) = pi conj(l)
(Legendre's relation and the rotation symmetry), so k = zeta is the kernel of PLANAR_SOLIDS.md, Proposition 2.
"""
from flint import arb, acb, ctx


def hex_constants(K):
    """returns A (arb), list G[1..K] with G[k] an arb enclosure of G_{6k} (real), and a function bound(k) >= |G_{6k}|
    valid for every k >= 1 (for tails)."""
    pi = arb.pi()
    sqrt3 = arb(3).sqrt()
    A = (2 / sqrt3).sqrt()
    # Eisenstein series G_6(tau) = 2 zeta(6) + 2 (2 pi i)^6 / 5! sum_{n>=1} sigma_5(n) q^n,  q = e^{2 pi i tau} = -e^{-pi sqrt 3}
    q = -(-pi * sqrt3).exp()
    aq = abs(q)
    nmax = 40
    s = arb(0)
    for n in range(1, nmax + 1):
        sig = sum(d ** 5 for d in range(1, n + 1) if n % d == 0)
        s += sig * q ** n
    # tail: sigma_5(n) <= n^6 ; sum_{n>nmax} n^6 |q|^n <= (nmax+1)^6 |q|^(nmax+1) / (1 - 2|q|)  (ratio ((n+1)/n)^6 |q| <= 2|q|)
    tail = arb(nmax + 1) ** 6 * aq ** (nmax + 1) / (1 - 2 * aq)
    s = s + arb(0, tail.upper())
    zeta6 = pi ** 6 / 945
    G6tau = 2 * zeta6 - 2 * (2 * pi) ** 6 / 120 * s           # (2 pi i)^6 = -(2 pi)^6
    G6 = G6tau / A ** 6
    # Laurent coefficients of wp: wp = z^-2 + sum_{n>=2} c_n z^{2n-2}, c_n = (2n-1) G_{2n}; c_2 = 0 (g_2 = 0), c_3 = 5 G_6
    nmax_c = 3 * K
    c = [arb(0)] * (nmax_c + 1)
    c[3] = 5 * G6
    for n in range(4, nmax_c + 1):
        acc = arb(0)
        for m in range(2, n - 1):
            if c[m] != 0 and c[n - m] != 0:
                acc += c[m] * c[n - m]
        c[n] = 3 * acc / ((2 * n + 1) * (n - 3))
    G = [None] + [c[3 * k] / (6 * k - 1) for k in range(1, K + 1)]

    # Shells of the lattice: |l| = A (6 points), sqrt3 A (6), 2A (6), sqrt7 A (12); all other points have |l| >= 3A.
    # Disks of radius A/2 about lattice points are disjoint; for |l| = t >= 3A and z in the disk about l,
    # |z| - A/2 <= t, so t^-6 <= average over that disk of (|z| - A/2)^-6, and
    #   sum_{|l|>=3A} |l|^-6 <= (4/(pi A^2)) int_{|z| >= 5A/2} (|z| - A/2)^-6 dA
    #                       = (8/A^2) int_{2A}^inf u^-6 (u + A/2) du = (8/A^2)(2A)^-4 (1/4 + 1/20) = 0.15 A^-6.
    S6 = 6 * (sqrt3 * A) ** -6 + 6 * (2 * A) ** -6 + 12 * (arb(7).sqrt() * A) ** -6 + (arb(15) / 100) * A ** -6

    def bound(k):
        """|G_{6k}| <= sum'|l|^{-6k} <= 6 A^{-6k} + S6 (sqrt3 A)^{-6(k-1)},  S6 >= sum_{|l| >= sqrt3 A} |l|^-6,
        using |l|^{-6k} = |l|^-6 |l|^{-6(k-1)} <= |l|^-6 (sqrt3 A)^{-6(k-1)} for |l| >= sqrt3 A."""
        return 6 * A ** (-6 * k) + S6 * (sqrt3 * A) ** (-6 * (k - 1))
    return A, G, bound


def check_against_float():
    import numpy as np, sys
    sys.path.insert(0, '/data/pb825/fr/zones/milton-07-clean-fable/work')
    import planar as pl
    ctx.prec = 128
    A, G, bound = hex_constants(8)
    for k in range(1, 9):
        print(k, G[k].str(20), pl._G6K[k - 1], float(bound(k).upper()))


if __name__ == "__main__":
    check_against_float()
