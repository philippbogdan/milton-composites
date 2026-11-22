"""High-precision (non-rigorous) evaluation of the boundary equations and Newton polishing of the reference curve.

The curve is a Laurent polynomial gamma(w) = sum_k a_k w^k, k = 1 mod 3, a_k real, w = e^{is}.
Kernel of the interior trace P q = Pi_+ q + Kcal q on n nodes (trapezoid rule):
    K(w,v) = v gamma'(v) zeta(gamma(v) - gamma(w)) - v/(v - w),   K(w,w) = (NG - G)/(2G),   G = w gamma'(w), NG = N^2 gamma.
M = -conj(G)/G,  g = P M,  W = P(M conj g).  Residual: area - F and Re W - r.
Everything here only proposes; the certificate re-does every estimate rigorously.
"""
import time
import numpy as np
from flint import arb, acb, acb_mat, ctx
import sblattice


def r_star(F):
    s = arb(113).sqrt()
    return (35 * s - 100) / 352 + (25 + 5 * s) * F / 88


class HP:
    """values of functions on the n nodes w_b = e^{2 pi i b/n} as lists of acb"""

    def __init__(self, n, prec=192, KZ=12):
        ctx.prec = prec
        self.n = n
        self.A, self.G6, _ = sblattice.hex_constants(KZ)
        self.KZ = KZ
        self.w = [acb(arb(2 * b) / n).exp_pi_i() for b in range(n)]
        # 1/(1 - e^{-2 pi i d/n}) = w_b/(w_b - w_a) for d = b - a
        self.E = [None] + [1 / (1 - acb(arb(-2 * d) / n).exp_pi_i()) for d in range(1, n)]

    def values(self, coef):
        """coef: dict k -> number (Laurent); returns values on the nodes"""
        n = self.n
        c = [acb(0)] * n
        for k, v in coef.items():
            c[k % n] += v
        return [x * n for x in acb.dft(c, inverse=True)]

    def coefs(self, vals):
        n = self.n
        out = acb.dft(vals)
        return [x / n for x in out]          # index k mod n

    def pplus(self, vals):
        n = self.n
        c = self.coefs(vals)
        for k in range(n // 2 + 1, n):
            c[k] = acb(0)
        c[n // 2] = c[n // 2] / 2
        return [x * n for x in acb.dft(c, inverse=True)]

    def zeta_reg(self, u):
        """zeta(u) for |u| small: 1/u - sum G_{6k} u^{6k-1}"""
        u2 = u * u
        u6 = u2 * u2 * u2
        acc = acb(self.G6[self.KZ])
        for k in range(self.KZ - 1, 0, -1):
            acc = acc * u6 + self.G6[k]
        return 1 / u - acc * u6 / u

    def set_curve(self, a):
        n = self.n
        self.a = dict(a)
        self.gam = self.values(a)
        self.G = self.values({k: k * v for k, v in a.items()})
        self.NG = self.values({k: k * k * v for k, v in a.items()})
        rows = n // 6 + 1
        t0 = time.time()
        K = []
        gam, G, E = self.gam, self.G, self.E
        for ia in range(rows):
            ga = gam[ia]
            row = []
            for b in range(n):
                if b == ia:
                    row.append((self.NG[ia] - G[ia]) / (2 * G[ia]))
                else:
                    u = gam[b] - ga
                    row.append(G[b] * self.zeta_reg(u) - E[(b - ia) % n])
            K.append(row)
        self.Kmat = acb_mat(K)
        self.ktime = time.time() - t0

    def extend(self, rowvals, c):
        """values on rows 0..n/6 of a function f with f(omega w) = omega^c f(w), f(conj w) = conj f(w); all nodes"""
        n = self.n
        third = n // 3
        out = [None] * n
        for ia in range(n // 6 + 1):
            out[ia] = rowvals[ia]
            if ia:
                out[n - ia] = rowvals[ia].conjugate()
        om = acb(arb(2) / 3).exp_pi_i()
        for j in (1, 2):
            fac = om ** (c * j)
            for ia in list(range(0, n // 6 + 1)) + list(range(n - n // 6, n)):
                tgt = (ia + j * third) % n
                if out[tgt] is None:
                    out[tgt] = fac * out[ia]
        return out

    def P(self, vals, c):
        n = self.n
        v = acb_mat(n, 1, vals)
        kq = self.Kmat * v
        rows = [kq[i, 0] / n for i in range(n // 6 + 1)]
        kq = self.extend(rows, c)
        pp = self.pplus(vals)
        return [x + y for x, y in zip(pp, kq)]

    def fields(self):
        M = [-(G.conjugate()) / G for G in self.G]
        g = self.P(M, 1)
        Mg = [m * x.conjugate() for m, x in zip(M, g)]
        W = self.P(Mg, 0)
        self.M, self.g, self.W = M, g, W
        return M, g, W

    def area(self):
        return arb.pi() * sum(k * v * v for k, v in self.a.items())

    def residual(self, F, r):
        """area - F and the cosine coefficients of Re W - r (k = 0, 3, ..., n/2)"""
        M, g, W = self.fields()
        c = self.coefs([x.real - r for x in W])
        n = self.n
        cos = [c[0].real] + [(c[k].real + c[n - k].real) for k in range(3, n // 2, 3)]
        return self.area() - F, cos, max(abs(x.imag.mid()) for x in W)
