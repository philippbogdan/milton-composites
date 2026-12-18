"""The four-rectangle cell of Section 2, in the continuum.

u = 1 where x1 < 2/5, w = 1 where x2 < 1/5, chi_sq = u + w - 2uw. Functions that are constant on
the four rectangles I_a x J_b (I_0 = [0,2/5), I_1 = [2/5,1), J_0 = [0,1/5), J_1 = [1/5,1)) are
handled exactly with Fractions. Series over Fourier modes are summed with explicit tail bounds.
"""
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np

I = [(Fr(0), Fr(2, 5)), (Fr(2, 5), Fr(1))]       # x1 intervals, I_0 is where u = 1
J = [(Fr(0), Fr(1, 5)), (Fr(1, 5), Fr(1))]       # x2 intervals, J_0 is where w = 1
AREA = [[(I[a][1] - I[a][0]) * (J[b][1] - J[b][0]) for b in (0, 1)] for a in (0, 1)]


def step(fn):
    """The step function with value fn(u, w) on each rectangle, as a 2x2 table [a][b]."""
    return [[Fr(fn(1 - a, 1 - b)) for b in (0, 1)] for a in (0, 1)]


CHI = step(lambda u, w: u + w - 2 * u * w)


def mean(F):
    return sum(F[a][b] * AREA[a][b] for a in (0, 1) for b in (0, 1))


def times(F, G):
    return [[F[a][b] * G[a][b] for b in (0, 1)] for a in (0, 1)]


def column_average(F):
    """Average over x2 (a function of x1): the projection onto the modes (k, 0), plus the mean."""
    lb = [J[b][1] - J[b][0] for b in (0, 1)]
    return [[sum(F[a][bb] * lb[bb] for bb in (0, 1))] * 2 for a in (0, 1)]


def row_average(F):
    la_ = [I[a][1] - I[a][0] for a in (0, 1)]
    return [[sum(F[aa][b] * la_[aa] for aa in (0, 1)) for b in (0, 1)] for _ in (0, 1)]


def centred(F):
    m = mean(F)
    return [[F[a][b] - m for b in (0, 1)] for a in (0, 1)]


F0 = mean(CHI)
TG = centred(column_average(CHI))   # T_g chi = Pi_{e1} chi : the centred column average
TH = centred(row_average(CHI))      # T_h chi = Pi_{e2} chi : the centred row average


# Fourier transforms. hat(q) = int e^{-2 pi i q x} over an interval.

def interval_hat(q, a0, a1):
    q = np.asarray(q, dtype=float)
    out = np.empty(q.shape, dtype=complex)
    z = q == 0
    out[z] = float(a1 - a0)
    qq = q[~z]
    out[~z] = (np.exp(-2j * np.pi * qq * float(a0)) - np.exp(-2j * np.pi * qq * float(a1))) / (2j * np.pi * qq)
    return out


def step_hat(F, q1, q2):
    """Fourier coefficient int F e^{-2 pi i (q1 x1 + q2 x2)} of a step function, on a grid of (q1, q2)."""
    out = 0
    for a in (0, 1):
        for b in (0, 1):
            out = out + float(F[a][b]) * np.multiply.outer(interval_hat(q1, *I[a]), interval_hat(q2, *J[b]))
    return out


def uhat(k):
    return interval_hat(k, *I[0])


def what(l):
    return interval_hat(l, *J[0])


# Closed forms of the one-dimensional sums (cf. sum_k cos(2 pi k x)/(k^2+c^2) = (pi/c) cosh(pi c(1-2x))/sinh(pi c)).

def S_u(c):
    """sum_{k>=1} |uhat(k)|^2 k^2/(k^2+c^2) = sum_{k>=1} sin^2(2 pi k/5) / (pi^2 (k^2+c^2))."""
    c = mp.mpf(c)
    return (mp.cosh(mp.pi * c) - mp.cosh(mp.pi * c / 5)) / (4 * mp.pi * c * mp.sinh(mp.pi * c))


def S_w(c):
    """sum_{l>=1} |what(l)|^2 l^2/(l^2+c^2) = sum_{l>=1} sin^2(pi l/5) / (pi^2 (l^2+c^2))."""
    c = mp.mpf(c)
    return (mp.cosh(mp.pi * c) - mp.cosh(3 * mp.pi * c / 5)) / (4 * mp.pi * c * mp.sinh(mp.pi * c))


def mu_off_axes(M, which, L=3000):
    """mu_sq(p - g) (which = 'p') or mu_sq(r - h) (which = 'r') for the selectors (eq:sel), as an
    interval [lo, hi]: the sum over l (resp. k) of the closed forms, with the tail bounded by
    S(c) <= coth(pi c)/(4 pi c) and sum_{l>L} 1/l^3 <= 1/(2L^2)."""
    M = mp.mpf(M)
    sM = mp.sqrt(M)
    tot = mp.mpf(0)
    for l in range(1, L + 1):
        if which == "p":     # mu(p-g) = 16 sum_{l>=1} |what(l)|^2 S_u(sqrt(M) l)
            tot += mp.sin(mp.pi * l / 5) ** 2 / (mp.pi ** 2 * l ** 2) * S_u(sM * l)
        else:                # mu(r-h) = 16 sum_{k>=1} |uhat(k)|^2 S_w(sqrt(M) k)
            tot += mp.sin(2 * mp.pi * l / 5) ** 2 / (mp.pi ** 2 * l ** 2) * S_w(sM * l)
    tail = 16 * mp.coth(mp.pi * sM) / (4 * mp.pi ** 3 * sM) / (2 * L ** 2)
    return 16 * tot, 16 * tot + tail


def phi_cell(M, K0=400):
    """Phi_sq(p, r) of (eq:Phi) for the selectors (eq:sel), as value and error bound.

    T_p chi = T_g chi + R_p, where R_p carries the modes (k, l) with kl != 0, weighted by p.
    Phi = 9 + 27 f + 175 (mu(g) + mu(p-g)) + 5175 (mu(h) + mu(r-h))
          + 7500 (K(g,h) + <(chi T_g chi) R_r> + <(chi T_h chi) R_p> + <chi R_p R_r>).
    The axis parts are exact; mu(p-g), mu(r-h) come from the closed forms; the three remaining
    terms are summed over |k|, |l| <= K0 with bounded tails."""
    mpg = mu_off_axes(M, "p")
    mrh = mu_off_axes(M, "r")
    ks = np.arange(-K0, K0 + 1)
    U, W = uhat(ks), what(ks)
    kk, ll = np.meshgrid(ks.astype(float), ks.astype(float), indexing="ij")
    mixed = (kk != 0) & (ll != 0)
    chihat = np.where(mixed, -2 * np.multiply.outer(U, W), 0)
    p = np.where(mixed, kk ** 2 / (kk ** 2 + M * ll ** 2 + (~mixed)), 0.0)
    r = np.where(mixed, ll ** 2 / (M * kk ** 2 + ll ** 2 + (~mixed)), 0.0)
    a, b = p * chihat, r * chihat                                    # coefficients of R_p, R_r
    c2 = np.abs(chihat) ** 2
    Sp, Sr = float((p * c2).sum()), float((r * c2).sum())
    Sp2, Sr2 = float((p * p * c2).sum()), float((r * r * c2).sum())
    out = {"mu_pg": mpg, "mu_rh": mrh}
    # cross terms <F R> = sum_m R^(m) F^(-m), F = chi T_g chi or chi T_h chi (step functions)
    cross, cross_err = 0.0, 0.0
    for F, coef, Sin, mtot in ((times(CHI, TG), b, Sr, mrh[1]), (times(CHI, TH), a, Sp, mpg[1])):
        Fh = step_hat(F, -ks, -ks)
        cF = float(F[0][0] - F[0][1] - F[1][0] + F[1][1])             # mixed modes of F are cF uhat what
        dev = np.abs(Fh[mixed] - cF * np.multiply.outer(np.conj(U), np.conj(W))[mixed]).max()
        assert dev < 1e-12, dev
        cross += float(np.real((coef * Fh).sum()))
        cross_err += abs(cF) / 2 * max(0.0, float(mtot) - Sin) + 1e-12
    # triple term <chi R_p R_r>, chi = u + w - 2uw, by matrix products of the truncated coefficients
    q = np.arange(-2 * K0, 2 * K0 + 1)
    Uq, Wq = uhat(-q), what(-q)                                      # int u e^{2 pi i q x1}, etc.
    idx = ks[:, None] + ks[None, :] + 2 * K0
    UH, WH = Uq[idx], Wq[idx]
    Tu = np.sum(UH * (a @ b[:, ::-1].T))
    Tw = np.sum(WH * (a.T @ b[::-1, :]))
    Tuw = np.sum(UH * (a @ WH @ b.T))
    tri = float(np.real(Tu + Tw - 2 * Tuw))
    tau_p = np.sqrt(max(0.0, float(mpg[1]) - Sp)) + 1e-9
    tau_r = np.sqrt(max(0.0, float(mrh[1]) - Sr)) + 1e-9
    tri_err = tau_p * np.sqrt(float(mrh[1])) + np.sqrt(Sp2) * tau_r
    mg, mh = mean(times(TG, TG)), mean(times(TH, TH))
    Kgh = mean(times(CHI, times(TG, TH)))
    phi = (9 + 27 * float(F0) + 175 * (float(mg) + float(mpg[0])) + 5175 * (float(mh) + float(mrh[0]))
           + 7500 * (float(Kgh) + cross + tri))
    err = 175 * float(mpg[1] - mpg[0]) + 5175 * float(mrh[1] - mrh[0]) + 7500 * (cross_err + tri_err) + 1e-9
    out.update(phi=phi, err=err)
    return out
