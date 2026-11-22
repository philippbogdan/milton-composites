#!/usr/bin/env python3
"""Exact verification (fractions only, standard library) of attainable shear intervals at prescribed
interior bulks for the crystal  C = I + (z h^T + h z^T)/3  (Kelvin; z=(1,1,1,0,0,0), h=(1,-1,0,0,0,0)).

Each tree in inner_example.json is a finite-rank laminate of rotated copies of the crystal:
leaves = integer quaternions, internal nodes = integer layer normal and rational fraction of the
second child.  Its effective stiffness A is computed exactly.  A record of sign type (eps,eta) gives
        x >= hydrostatic observable,   y >= 5 * shear observable
of an attainable isotropic pair:
  plain root : x = e:A^eps e, y = Tr(D A^eta)   (isotropisation lemma, RESULT.md)
  root F     : x >= xJ^eps, y >= 5 xD^eta for the roots of the quadratics (E)/(F) of CONSTRUCTIONS.md,
               enclosed by exact sign checks.
By (23)-(24) of REGION.md, with a = 3k, every shear modulus m = b/2 with
     max_eps edge_{eps,+}(a^eps)/5  <=  b  <=  5 / max_eps edge_{eps,-}(a^eps)
is attainable at that exact bulk, where edge(x0) = min{ sum l_i y_i : sum l_i x_i <= x0, l in simplex }.
Coordinates: raw strain components (11,22,33,23,13,12); a stiffness is the matrix K of its energy.
"""
import json, os, sys
from fractions import Fraction as Fr

W = [1, 1, 1, 2, 2, 2]
PAIRS = [(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A):
    return [list(r) for r in zip(*A)]
def inv(A):
    n = len(A); M = [list(map(Fr, A[i])) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [v / pv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [row[n:] for row in M]

def quat_rot(q):
    w, x, y, z = map(Fr, q); s = w * w + x * x + y * y + z * z
    R = [[w*w + x*x - y*y - z*z, 2*(x*y - z*w), 2*(x*z + y*w)],
         [2*(x*y + z*w), w*w - x*x + y*y - z*z, 2*(y*z - x*w)],
         [2*(x*z - y*w), 2*(y*z + x*w), w*w - x*x - y*y + z*z]]
    return [[v / s for v in row] for row in R]

def strain_map(Rm):
    """6x6 matrix Q with raw(R^T E R) = Q raw(E)."""
    Q = [[Fr(0)] * 6 for _ in range(6)]
    for J, (k, l) in enumerate(PAIRS):
        for kk, ll in ({(k, l), (l, k)}):
            for I, (i, j) in enumerate(PAIRS):
                Q[I][J] += Rm[kk][i] * Rm[ll][j]          # (R^T E R)_{ij} = sum R_ki E_kl R_lj
    return Q

def rotate(K, q):
    Q = strain_map(quat_rot(q))
    return matmul(transpose(Q), matmul(K, Q))

def jump_basis(n):
    """raw components of n (.) e_k, k=1..3, as a 6x3 matrix."""
    U = [[Fr(0)] * 3 for _ in range(6)]
    for k in range(3):
        for I, (i, j) in enumerate(PAIRS):
            U[I][k] = (Fr(n[i]) * int(j == k) + Fr(n[j]) * int(i == k)) / 2
    return U

def laminate(K1, K2, th, n):
    """Exact simple laminate; th = fraction of K2."""
    if not 0 <= th <= 1 or len(n) != 3 or not any(n):
        raise ValueError('a laminate requires a fraction in [0,1] and a nonzero three-vector normal')
    U = jump_basis(n); Ut = transpose(U)
    th1 = 1 - th
    Dl = [[K1[i][j] - K2[i][j] for j in range(6)] for i in range(6)]
    At = [[th * K1[i][j] + th1 * K2[i][j] for j in range(6)] for i in range(6)]
    P = matmul(Ut, matmul(At, U)); Q = matmul(Ut, Dl)
    S = matmul(inv(P), Q)
    QtS = matmul(transpose(Q), S)
    return [[th1 * K1[i][j] + th * K2[i][j] - th1 * th * QtS[i][j] for j in range(6)] for i in range(6)]

def hydro(K):
    return sum(K[i][j] for i in range(3) for j in range(3)) / 3
def trace(K):
    return sum(K[i][i] / W[i] for i in range(6))
def trace_inv(Ki):
    return sum(Ki[i][i] * W[i] for i in range(6))

def crystal():
    K = [[Fr(int(i == j)) * W[i] for j in range(6)] for i in range(6)]      # Kelvin identity -> raw W
    z = [1, 1, 1, 0, 0, 0]; h = [1, -1, 0, 0, 0, 0]
    for i in range(6):
        for j in range(6):
            K[i][j] += Fr(z[i] * h[j] + h[i] * z[j], 3)
    return K

def tree_tensor(t, C):
    den = t['den']
    nl = len(t['quats'])
    assert nl >= 1 and nl & (nl - 1) == 0, "number of leaves must be a power of two"
    assert len(t['fractions']) == nl - 1 and len(t['normals']) == nl - 1
    assert all(any(q) for q in t['quats']) and all(any(n) for n in t['normals']), "zero quaternion or normal"
    assert all(0 <= f <= den for f in t['fractions']), "fraction outside [0,1]"
    assert t['eps'] in (1, -1) and t['eta'] in (1, -1) and t['root'] in ('P', 'F')
    level = [rotate(C, q) for q in t['quats']]
    off = 0
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            nxt.append(laminate(level[i], level[i + 1], Fr(t['fractions'][off], den), t['normals'][off])); off += 1
        level = nxt
    return level[0]

def froot_bounds(K, n):
    """Rational enclosures [lo,hi] of the positive roots xJ, xD of the quadratics (E)."""
    U = jump_basis(n); Ut = transpose(U)
    G = matmul(U, matmul(inv(matmul(Ut, matmul(K, U))), Ut))
    Wm = [[Fr(W[i]) * int(i == j) for j in range(6)] for i in range(6)]
    KG = matmul(K, G); WG = matmul(Wm, G)
    KGK = matmul(KG, K)
    c0 = [[K[i][j] - KGK[i][j] for j in range(6)] for i in range(6)]
    KGW = matmul(KG, Wm); WGK = matmul(WG, K)
    c1 = [[-Wm[i][j] + WGK[i][j] + KGW[i][j] for j in range(6)] for i in range(6)]
    WGW = matmul(WG, Wm)
    c2 = [[-WGW[i][j] for j in range(6)] for i in range(6)]
    out = []
    for which in ('J', 'D'):
        co = []
        for M in (c0, c1, c2):
            hj = hydro(M)
            co.append(hj if which == 'J' else trace(M) - hj)
        z0, l, mq = co                                  # F(x) = z0 + l x + mq x^2, mq < 0 < z0
        assert z0 > 0 and mq < 0
        F = lambda x: z0 + l * x + mq * x * x
        x = (-float(l) - (float(l) ** 2 - 4 * float(mq) * float(z0)) ** 0.5) / (2 * float(mq))
        lo = Fr(x).limit_denominator(10 ** 12) - Fr(1, 10 ** 10); hi = lo + Fr(2, 10 ** 10)
        assert lo > 0 and F(lo) > 0 and F(hi) < 0, "root enclosure failed"
        out.append((lo, hi))
    return out

def edge(pts, x0):
    best = None
    ok = [p for p in pts if p[0] <= x0]; hi = [p for p in pts if p[0] > x0]
    for (x1, y1) in ok:
        cand = [y1] + [y1 + (x0 - x1) / (x2 - x1) * (y2 - y1) for (x2, y2) in hi]
        m = min(cand)
        best = m if best is None or m < best else best
    return best

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'inner_example.json')))
    C = crystal()
    pts = {(e, h): [] for e in (1, -1) for h in (1, -1)}
    for t in data['trees']:
        K = tree_tensor(t, C)
        eps, eta = t['eps'], t['eta']
        if t['root'] == 'P':
            Ki = inv(K)
            x = hydro(K) if eps > 0 else hydro(Ki)
            y = (trace(K) - hydro(K)) if eta > 0 else (trace_inv(Ki) - hydro(Ki))
        else:
            (jl, jh), (dl, dh) = froot_bounds(K, t['root_normal'])
            x = jh if eps > 0 else 1 / jl
            y = 5 * dh if eta > 0 else 5 / dl
        pts[(eps, eta)].append((x, y))
    print("trees evaluated exactly:", len(data['trees']))
    ok = True
    for num, den in data['targets']:
        a = Fr(num, den)
        lo = [edge(pts[(e, 1)], a ** e) for e in (1, -1)]
        hi = [edge(pts[(e, -1)], a ** e) for e in (1, -1)]
        if None in lo or None in hi:
            print("k = %s: no certificate" % (a / 3)); ok = False; continue
        blo = max(lo) / 5; bhi = 5 / max(hi)
        good = blo <= bhi
        ok &= good
        P = 10 ** 7                                     # outward-safe decimals by integer rounding
        lo_i = -((-(blo / 2) * P).__floor__())          # ceil
        hi_i = ((bhi / 2) * P).__floor__()
        assert Fr(lo_i, P) >= blo / 2 and Fr(hi_i, P) <= bhi / 2
        print("k = %-6s every shear in [0.%07d, 0.%07d] is attainable%s" % (a / 3, lo_i, hi_i, "" if good else "  (EMPTY)"))
    print("ALL CHECKS PASSED" if ok else "FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
