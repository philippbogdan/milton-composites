"""Rigorous enclosure of the boundary kernel and of the inverse divided difference.

Curve gamma(w) = sum_k a_k w^k (k = 1 mod 3, exact dyadic a_k).  Divided difference D(w,v) = (gamma(v)-gamma(w))/(v-w).
Kernel of the interior trace P q = Pi_+ q + Kcal q,  (Kcal q)_i = sum_j K_ij q_{-j}, with
    K(w,v) = v d/dv log D(w,v) + G(v) Rlat(gamma(v) - gamma(w)),   Rlat(u) = zeta(u) - 1/u = -sum G_{6k} u^{6k-1}.
On the torus K = G(v) zeta(gamma(v)-gamma(w)) - v/(v-w)  (v != w),  K(w,w) = (NG - G)/(2G).
"""
import time
import numpy as np
from flint import arb, acb, arb_poly, arb_mat, fmpz, fmpz_poly, ctx
import sblattice
from sbrig import wpow, up, TAU, SIG


# ------------------------------------------------------------------------------------------------ trial inverse of D
def divided_difference_int(A):
    """A: dict k -> int (curve coefficients times 2^p).  Returns dict (i,j) -> int with D = 2^-p * this."""
    D = {}
    for k, c in A.items():
        if c == 0:
            continue
        if k > 0:
            for i in range(k):
                D[(i, k - 1 - i)] = D.get((i, k - 1 - i), 0) + c
        elif k < 0:
            for t in range(-k):
                key = (-1 - t, k + t)
                D[key] = D.get(key, 0) - c
    return D


def trial_inverse(A, p, B, rho, nU=3072, q=56, log=print):
    """Propose U ~ 1/D (float FFT), round to U_int 2^-q on |i|+|j| <= B, i+j = 0 mod 3, and bound exactly
        delta = ||1 - D U||_rho ,  ||U||_rho , ||U||_sigma.
    Norm: ||F||_x = sum |F_ij| x^{|i|+|j|}.  Returns (delta, nUrho, nUsig) as exact arb upper bounds."""
    t0 = time.time()
    D = divided_difference_int(A)
    # float proposal
    arr = np.zeros((nU, nU))
    for (i, j), c in D.items():
        arr[i % nU, j % nU] += c * 2.0 ** -p
    vals = np.fft.ifft2(arr) * nU * nU                  # D(w_a, v_b) = sum D_ij w_a^i v_b^j
    inv = np.fft.fft2(1.0 / vals) / (nU * nU)           # coefficients of 1/D
    U = {}
    for i in range(-B, B + 1):
        jr = B - abs(i)
        for j in range(-jr, jr + 1):
            if (i + j) % 3:
                continue
            v = inv[i % nU, j % nU].real
            z = int(round(v * 2.0 ** q))
            if z:
                U[(i, j)] = z
    log('  trial inverse: %d coefficients of D, %d of U (proposal %.1fs)' % (len(D), len(U), time.time() - t0))
    # exact product by Kronecker substitution
    t0 = time.time()
    DiL = min(i for i, j in D); DiH = max(i for i, j in D)
    DjL = min(j for i, j in D); DjH = max(j for i, j in D)
    UiL = min(i for i, j in U); UiH = max(i for i, j in U)
    UjL = min(j for i, j in U); UjH = max(j for i, j in U)
    S = (DjH + UjH) - (DjL + UjL) + 1

    def pack(T, iL, jL, iH):
        enc = [0] * ((iH - iL + 1) * S)
        for (i, j), c in T.items():
            enc[(i - iL) * S + (j - jL)] += c
        return fmpz_poly(enc)
    prod = pack(D, DiL, DjL, DiH) * pack(U, UiL, UjL, UiH)
    co = prod.coeffs()
    log('  product of length %d in %.1fs' % (len(co), time.time() - t0))
    t0 = time.time()
    iL = DiL + UiL; jL = DjL + UjL
    one = fmpz(2) ** (p + q)
    # weighted norm in exact integers: weights ceil(2^60 rho^m)
    WB = 60
    mmax = (DiH + UiH - iL) + S + abs(iL) + abs(jL) + 2
    wr = [int((wpow(rho, m) * arb(2) ** WB).upper().ceil().unique_fmpz()) + 1 for m in range(mmax + 1)]
    total = 0
    found_one = False
    for pos, c in enumerate(co):
        if c == 0:
            continue
        i = pos // S + iL
        j = pos % S + jL
        if i == 0 and j == 0:
            c = c - one
            found_one = True
        total += abs(int(c)) * wr[abs(i) + abs(j)]
    assert found_one
    delta = arb(total) / (arb(2) ** (p + q + WB))
    ws = {}

    def unorm(x):
        s = 0
        tab = [int((wpow(x, m) * arb(2) ** WB).upper().ceil().unique_fmpz()) + 1 for m in range(2 * B + 2)]
        for (i, j), c in U.items():
            s += abs(c) * tab[abs(i) + abs(j)]
        return arb(s) / arb(2) ** (q + WB)
    nr = unorm(rho)
    ns = unorm(SIG)
    log('  ||1-DU||_rho <= %.3e, ||U||_rho <= %.2f, ||U||_sig <= %.2f  (%.1fs)' % (float(delta), float(nr), float(ns), time.time() - t0))
    return up(delta), up(nr), up(ns), U


# ------------------------------------------------------------------------------------------------ kernel enclosure
def kernel_enclosure(a, nK, LK, BK, log=print, KZ=12, prec=128):
    """a: dict k -> exact arb.  Returns blocks {c: (I, J, arb_mat)} with (Kcal q)_i = sum_{j in J} M[i,j] q_{-j}
    for q supported on k = c mod 3 (c = 0, 1), I = {i = c mod 3, |i| <= LK}, J = {j = -c mod 3, |j| <= LK},
    and epsK >= sum over all (i,j) of |K_ij - Khat_ij| TAU^{|i|}  (Khat = 0 outside the blocks).
    BK must bound ||K||_rho = sum |K_ij| rho^{|i|+|j|} for some rho with (TAU/rho)^(nK/2) small; we pass the
    alias term 2 BK (TAU/rho)^(nK/2) in as BK already multiplied: BK = alias bound."""
    old = ctx.prec
    ctx.prec = prec
    n = nK
    assert n % 6 == 0
    t0 = time.time()
    A, G6, gbound = sblattice.hex_constants(KZ + 2)
    # values of gamma, G = N gamma, NG on the grid
    def vals(coef):
        c = [acb(0)] * n
        for k, v in coef.items():
            c[k % n] += v
        return [x * n for x in acb.dft(c, inverse=True)]
    gam = vals(a)
    Gv = vals({k: k * v for k, v in a.items()})
    NGv = vals({k: k * k * v for k, v in a.items()})
    # |u| bound on the grid: |gamma(v)-gamma(w)| <= 2 sum |a_k|
    umax = up(2 * sum((v.abs_upper() for v in a.values()), arb(0)))
    assert umax < A
    # zeta tail beyond KZ terms: sum_{k>KZ} |G_{6k}| umax^{6k-1}
    tail = arb(0)
    for k in range(KZ + 1, KZ + 400):
        tail += gbound(k) * umax ** (6 * k - 1)
    ratio = (umax / A) ** 6
    assert ratio < arb(1) / 2
    tail = up(tail + gbound(KZ + 400) * umax ** (6 * (KZ + 400) - 1) * 2)
    gmax = up(sum((abs(k) * v.abs_upper() for k, v in a.items()), arb(0)))
    zt = up(tail * gmax)           # bound for |G(v) * zeta tail|
    log('  kernel grid n=%d: zeta tail per entry <= %.2e ; |u| <= %.4f' % (n, float(zt), float(umax)))
    Gz = [acb(G6[k]) for k in range(1, KZ + 1)]
    E = [None] + [1 / (1 - acb(arb(-2 * d) / n).exp_pi_i()) for d in range(1, n)]
    zball = acb(arb(0, zt), arb(0, zt))
    rows = n // 6 + 1
    R = []
    for ia in range(rows):
        ga = gam[ia]
        row = [None] * n
        for b in range(n):
            if b == ia:
                row[b] = (NGv[ia] - Gv[ia]) / (2 * Gv[ia])
                continue
            u = gam[b] - ga
            u2 = u * u
            u6 = u2 * u2 * u2
            acc = Gz[KZ - 1]
            for k in range(KZ - 2, -1, -1):
                acc = acc * u6 + Gz[k]
            z = 1 / u - acc * u6 / u
            row[b] = Gv[b] * z - E[(b - ia) % n] + zball
        R.append([x / n for x in acb.dft(row)])
        if ia % 200 == 0:
            log('    row %d/%d  (%.0fs)' % (ia, rows, time.time() - t0))
    log('  rows done in %.0fs' % (time.time() - t0))
    # fill rows n/6 < a < n/3:  R_{n/3-a}[j] = omega^{2j} conj(R_a[j])
    third = n // 3
    om = [acb(arb(2 * ((2 * j) % 3)) / 3).exp_pi_i() for j in range(3)]
    full = R + [None] * (third - rows)
    for a2 in range(rows, third):
        a1 = third - a2
        full[a2] = [om[j % 3] * full[a1][j].conjugate() for j in range(n)]
    # n-th roots of unity: root[m] = e^{2 pi i m/n};  w_a^j = root[(a j) mod n]
    root = [acb(arb(2 * m) / n).exp_pi_i() for m in range(n)]
    blocks = {}
    drop = arb(0)
    t1 = time.time()
    Lw = [wpow(TAU, m) for m in range(n // 2 + 2)]
    for c in (0, 1):
        I = [i for i in range(-LK, LK + 1) if i % 3 == c]
        J = [j for j in range(-LK, LK + 1) if (-j) % 3 == c]
        Ipos = {i: t for t, i in enumerate(I)}
        Mat = arb_mat(len(I), len(J))
        for tj, j in enumerate(J):
            jm = j % n
            seq = [full[a_][jm] * root[(a_ * j) % n] for a_ in range(third)]
            out = acb.dft(seq)
            for l in range(third):
                i = (-j + 3 * l) % n
                if i >= n // 2:
                    i -= n
                val = out[l] * 3 / n
                if i in Ipos:
                    Mat[Ipos[i], tj] = val.real
                else:
                    drop += val.abs_upper() * Lw[abs(i)]
        blocks[c] = (I, J, Mat)
    log('  columns for |j| <= LK done in %.0fs' % (time.time() - t1))
    # columns with |j| > LK (all classes needed only for c = 0, 1, but bound all): sum_i |K~_ij| TAU^|i|
    #   <= TAU^{n/2} (3/n) * (n/3) * max... use |K~_ij| <= (3/n) sum_a |R_a[j]|  => sum_i <= TAU^{n/2} sum_a |R_a[j]|
    big = Lw[n // 2 + 1]
    for jm in range(n):
        j = jm if jm < n // 2 else jm - n
        if abs(j) <= LK:
            continue
        s = arb(0)
        for a_ in range(third):
            s += full[a_][jm].abs_upper()
        drop += s * big
    log('  dropped mass %.3e ; alias %.3e  (%.0fs total)' % (float(drop), float(BK), time.time() - t0))
    ctx.prec = old
    epsK = up(drop + BK)
    return blocks, epsK

