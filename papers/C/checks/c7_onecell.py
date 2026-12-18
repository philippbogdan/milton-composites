"""Section 7 (One cell: proof of Theorem 'One cell')."""
import itertools

import numpy as np

from common import check, close, rand_spd, require


@check("s7_means", "Step 3: with weights p_j/r and (1-p_j)/r, the arithmetic mean of T_R +- delta b_j and of the fractions is exactly (f, T_R) + (delta/r) sum x_j b_j; the harmonic mean agrees up to c delta^2")
def _():
    rng = np.random.default_rng(701)
    out = []
    for m in (2, 3, 5):
        T = rand_spd(rng, m)
        f = 0.4
        idx = [(i, j) for i in range(m) for j in range(i, m)]
        r = 1 + len(idx)
        # an orthonormal basis of R x Sym(R)
        basis = [(1.0, np.zeros((m, m)))]
        for i, j in idx:
            E = np.zeros((m, m)); E[i, j] = E[j, i] = 1.0 if i == j else 1 / np.sqrt(2)
            basis.append((0.0, E))
        G = rng.normal(size=(r, r)); Qo, _ = np.linalg.qr(G)  # a rotated orthonormal basis
        basis = [(sum(Qo[a, k] * basis[a][0] for a in range(r)), sum(Qo[a, k] * basis[a][1] for a in range(r))) for k in range(r)]
        x = rng.uniform(-1, 1, r)
        p = (1 + x) / 2
        ratios = []
        for delta in (1e-2, 1e-3, 1e-4):
            wts, Ts, fs = [], [], []
            for jj, (bf, bT) in enumerate(basis):
                for sg, w in ((1, p[jj] / r), (-1, (1 - p[jj]) / r)):
                    wts.append(w); Ts.append(T + sg * delta * bT); fs.append(f + sg * delta * bf)
            close(sum(wts), 1, 1e-14, "weights")
            target_T = T + delta / r * sum(xj * bT for xj, (bf, bT) in zip(x, basis))
            target_f = f + delta / r * sum(xj * bf for xj, (bf, bT) in zip(x, basis))
            close(sum(w * Ti for w, Ti in zip(wts, Ts)), target_T, 1e-13, "arithmetic mean")
            close(sum(w * fi for w, fi in zip(wts, fs)), target_f, 1e-14, "fractions")
            Hm = np.linalg.inv(sum(w * np.linalg.inv(Ti) for w, Ti in zip(wts, Ts)))
            ratios.append(np.linalg.norm(Hm - target_T) / delta ** 2)
        require(max(ratios) < 10 * min(ratios) + 1e-6 and max(ratios) < 100, f"harmonic mean error / delta^2: {ratios}")
        out.append(f"{max(ratios):.2f}")
    return "harmonic error / delta^2 at most " + ", ".join(out)


@check("s7_transition", "Step 3: cutting each cube of the room into s^d cubes, s a multiple of r, gives r M cubes with M > delta^-2; among the M cubes of an index, m + (M-m-1) + 1 = M (m < M); the share of Q_{j+} differs from p_j by at most 1/M; the cubes in transition have total volume at most 1/M")
def _():
    rng = np.random.default_rng(702)
    for M in (5, 17, 200):
        for d in (2, 3):
            for p in list(rng.uniform(0, 1, 50)) + [0.0, 0.5, 1.0]:
                m = int(np.floor(M * p)); th = M * p - m
                count = m + (M - m - 1 if m < M else 0) + (1 if m < M else 0)
                require(count == M, "count")
                plus = m + ((2 * th - 1) ** d if th >= 0.5 and m < M else 0)
                require(abs(plus / M - p) <= 1 / M + 1e-12, "share")
            r = 7
            require(r * (1 / (r * M)) <= 1 / M + 1e-15, "transition volume")
    # each of the q cubes of the room is cut into s^d congruent cubes with s a multiple of r: r M cubes in all, M > delta^-2
    for q in (1, 5, 12):
        for r in (2, 6, 10):
            for d in (2, 3):
                for delta in (0.3, 0.05):
                    s = r
                    while q * s ** d / r <= delta ** -2:
                        s += r
                    require((s ** d) % r == 0 and (q * s ** d) % r == 0, "a multiple of r")
                    M = q * s ** d // r
                    require(M > delta ** -2 and r * M == q * s ** d, "r M cubes, M > delta^-2")
    return "ok"
