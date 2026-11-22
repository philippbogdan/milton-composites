"""Exact (rational) evaluation of second-order laminate trees for cubic crystals.

Leaves: rotations from integer quaternions; marker K_R = sum_m (R e_m)^{(x)4} - (1/5) sym(delta delta).
Node with branch means m1, m2, fraction theta of the second branch and integer normal n contributes
   w * theta(1-theta) * q(n; Delta),  Delta = m1 - m2,
   q(n; Delta) = 2|Delta.n|^2/|n|^2 + (3r-2)|Delta:(n n)|^2/|n|^4      (B = aJ + D, r = 1/(a+2)),
so the tree value is  W(r) = alpha + beta r  with rational alpha, beta, and gamma_tree(r) = (5/6) W(r).
"""
import json, sys
from fractions import Fraction as Fr
import itertools

def quat_rot(q):
    w, x, y, z = map(Fr, q); s = w * w + x * x + y * y + z * z
    R = [[w*w + x*x - y*y - z*z, 2*(x*y - z*w), 2*(x*z + y*w)],
         [2*(x*y + z*w), w*w - x*x + y*y - z*z, 2*(y*z - x*w)],
         [2*(x*z - y*w), 2*(y*z + x*w), w*w - x*x - y*y + z*z]]
    return [[v / s for v in row] for row in R]

IDX = [(i, j, k, l) for i in range(3) for j in range(i, 3) for k in range(j, 3) for l in range(k, 3)]   # 15 sorted index tuples
def sym_get(T, i, j, k, l):
    return T[tuple(sorted((i, j, k, l)))]

def marker(q):
    """Fully symmetric part sum_m (R e_m)^4 as a dict on sorted indices (the isotropic part cancels in differences)."""
    R = quat_rot(q)
    T = {}
    for idx in IDX:
        i, j, k, l = idx
        T[idx] = sum(R[i][m] * R[j][m] * R[k][m] * R[l][m] for m in range(3))
    return T

def comb(T1, T2, a, b):
    return {idx: a * T1[idx] + b * T2[idx] for idx in IDX}

def qparts(D, n):
    """(|D.n|^2/|n|^2, |D:nn|^2/|n|^4) exactly."""
    nn = sum(Fr(v) * v for v in n)
    s1 = Fr(0)
    for i in range(3):
        for k in range(3):
            for l in range(3):
                v = sum(sym_get(D, i, j, k, l) * n[j] for j in range(3))
                s1 += v * v
    s2 = Fr(0)
    for k in range(3):
        for l in range(3):
            v = sum(sym_get(D, i, j, k, l) * n[i] * n[j] for i in range(3) for j in range(3))
            s2 += v * v
    return s1 / nn, s2 / (nn * nn)

def tree_value(t):
    """Returns (alpha, beta) with W(r) = alpha + beta*r."""
    den = t['den']
    level = [(marker(q), Fr(0), Fr(0)) for q in t['quats']]
    off = 0
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            (m1, a1, b1), (m2, a2, b2) = level[i], level[i + 1]
            th = Fr(t['fractions'][off], den); n = t['normals'][off]; off += 1
            assert 0 <= th <= 1 and any(n)
            D = comb(m1, m2, Fr(1), Fr(-1))
            s1, s2 = qparts(D, n)
            c = th * (1 - th)
            nxt.append((comb(m1, m2, 1 - th, th), c * (2 * s1 - 2 * s2) + (1 - th) * a1 + th * a2, c * 3 * s2 + (1 - th) * b1 + th * b2))
        level = nxt
    return level[0][1], level[0][2]

if __name__ == "__main__":
    # numerical cross-check against the floating-point Gamma formula
    sys.path.insert(0, '.'); sys.path.insert(0, '../scripts')
    import numpy as np
    from so2tree import SOTree
    rng = np.random.default_rng(3)
    d = 3; T = SOTree(d, 0.29)
    qs = rng.integers(-9, 10, size=(8, 4)); ns = rng.integers(-5, 6, size=(7, 3)); fr = rng.integers(1, 99, size=7)
    x = np.concatenate([qs.ravel().astype(float), ns.ravel().astype(float), np.log(fr / (100 - fr))])
    Wf, _ = T.fg(x, want_grad=False)
    a, b = tree_value(dict(den=100, quats=qs.tolist(), normals=ns.tolist(), fractions=[int(v) for v in fr]))
    print("float W:", Wf, "  exact alpha+beta*r:", float(a + b * Fr(29, 100)))
