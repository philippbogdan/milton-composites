#!/usr/bin/env python3
"""Exact verification (fractions only, standard library) of attainable shear intervals at the two EXACT
Hill bulks of the crystal C = I + (z h^T + h z^T)/3 (Kelvin), kappa_V = 1/3 and kappa_R = 1/9.

Each structure in endpoint_example.json is a 32-grain laminate of rotated copies of the crystal,
built from rational operations only:
   M0 = crystal rotated by an integer quaternion
   M1 = twin(M0; axis w, fraction theta)                (second layer = half-turn image about w)
   M2 = twin(M1; e1, 1/2),  M3 = twin(M2; e2, 1/2)      (hydrostatic response matrix becomes diagonal)
   M4, M5 = the two coordinate swaps of CONSTRUCTIONS.md (response becomes isotropic)
Voigt side: every layering has normal n with (Sigma_1 - Sigma_2) n = 0 for the hydrostatic stress
responses Sigma_i, so the uniform hydrostatic strain is exact; Reuss side: n = half-turn axis, the
strain responses to hydrostatic stress differ by n (.) v.  The script checks these jump conditions and
the final identity  M5 e = a_H e  EXACTLY, a_H = 3 kappa_V or 3 kappa_R.  The self-consistent root (F)
of CONSTRUCTIONS.md with a rational normal then gives an isotropic pair whose bulk is exactly the Hill
bulk (checked: F_J(a_H) = 0) and whose shear root is enclosed by exact sign checks.  The interval
between the low-shear and the high-shear structure is attainable at that exact bulk by (25).
"""
import json, os, sys
from fractions import Fraction as Fr
from math import isqrt

W = [1, 1, 1, 2, 2, 2]
PAIRS = [(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]
ONE = [1, 1, 1, 0, 0, 0]

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A):
    return [list(r) for r in zip(*A)]
def inv(A, positive=False):
    n = len(A); M = [list(map(Fr, A[i])) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        if positive and M[c][c] <= 0:
            raise ValueError('stiffness must be positive definite')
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
def halfturn(w):
    s = sum(Fr(v) * v for v in w)
    return [[2 * Fr(w[i]) * w[j] / s - int(i == j) for j in range(3)] for i in range(3)]
def strain_map(Rm):
    Q = [[Fr(0)] * 6 for _ in range(6)]
    for J, (k, l) in enumerate(PAIRS):
        for kk, ll in ({(k, l), (l, k)}):
            for I, (i, j) in enumerate(PAIRS):
                Q[I][J] += Rm[kk][i] * Rm[ll][j]
    return Q
def rotate(K, Rm):
    Q = strain_map(Rm)
    return matmul(transpose(Q), matmul(K, Q))
def jump_basis(n):
    U = [[Fr(0)] * 3 for _ in range(6)]
    for k in range(3):
        for I, (i, j) in enumerate(PAIRS):
            U[I][k] = (Fr(n[i]) * int(j == k) + Fr(n[j]) * int(i == k)) / 2
    return U
def laminate(K1, K2, th, n):
    if not 0 <= th <= 1 or len(n) != 3 or not any(n):
        raise ValueError('a laminate requires a fraction in [0,1] and a nonzero three-vector normal')
    U = jump_basis(n); Ut = transpose(U); th1 = 1 - th
    Dl = [[K1[i][j] - K2[i][j] for j in range(6)] for i in range(6)]
    At = [[th * K1[i][j] + th1 * K2[i][j] for j in range(6)] for i in range(6)]
    P = matmul(Ut, matmul(At, U)); Q = matmul(Ut, Dl)
    S = matmul(inv(P), Q); QtS = matmul(transpose(Q), S)
    return [[th1 * K1[i][j] + th * K2[i][j] - th1 * th * QtS[i][j] for j in range(6)] for i in range(6)]
def hydro(K):
    return sum(K[i][j] for i in range(3) for j in range(3)) / 3
def trace(K):
    return sum(K[i][i] / W[i] for i in range(6))
def vec_to_mat(t, dual):
    """dual raw vector (stress-like) -> matrix: shear entries halved; strain raw vector -> matrix."""
    h = Fr(1, 2) if dual else Fr(1)
    return [[t[0], t[5] * h, t[4] * h], [t[5] * h, t[1], t[3] * h], [t[4] * h, t[3] * h, t[2]]]
def resp(K, side):
    """Voigt: stress response to the strain I (times a constant); Reuss: strain response to the stress I."""
    if side > 0:
        return vec_to_mat([sum(K[i][j] * ONE[j] for j in range(6)) for i in range(6)], True)
    Ki = inv(K)
    return vec_to_mat([sum(Ki[i][j] * ONE[j] for j in range(6)) for i in range(6)], False)
def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def mv(A, v):
    return [sum(A[i][j] * v[j] for j in range(3)) for i in range(3)]

CHECKS = []
def layer(K1, K2, th, n, side):
    """Exact laminate, with exact verification of the hydrostatic jump condition."""
    S1, S2 = resp(K1, side), resp(K2, side)
    Dm = [[S1[i][j] - S2[i][j] for j in range(3)] for i in range(3)]
    if side > 0:
        ok = all(v == 0 for v in mv(Dm, n))                       # (Sigma1 - Sigma2) n = 0
    else:                                                          # Dm = n (.) v for some v
        nn = sum(Fr(a) * a for a in n)
        Dn = mv(Dm, n); s = sum(Fr(n[i]) * Dn[i] for i in range(3))
        v = [(2 * Dn[i] - Fr(n[i]) * s / nn) / nn for i in range(3)]
        ok = all(Dm[i][j] == (Fr(n[i]) * v[j] + Fr(n[j]) * v[i]) / 2 for i in range(3) for j in range(3))
    CHECKS.append(ok)
    return laminate(K1, K2, th, n)

def twin(K, w, th, side):
    Q = halfturn(w)
    K2 = rotate(K, Q)
    Sg = resp(K, side)
    ww = sum(Fr(a) * a for a in w)
    Sw = mv(Sg, w); c = sum(Fr(w[i]) * Sw[i] for i in range(3)) / ww
    u = [Sw[i] - c * w[i] for i in range(3)]
    if side > 0:
        n = cross(w, u)
        if all(v == 0 for v in n):
            n = cross(w, [1, 2, 3])
            if not any(n):
                n = list(w)
    else:
        n = list(w)
    return layer(K, K2, th, n, side)

E = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
def swap(K, i, j, k, th, side):
    w = [E[i][m] + E[j][m] for m in range(3)]
    K2 = rotate(K, halfturn(w))
    n = E[k] if side > 0 else w
    return layer(K, K2, th, n, side)

def pipe(K, side):
    K = twin(K, E[0], Fr(1, 2), side)
    K = twin(K, E[1], Fr(1, 2), side)
    S = resp(K, side)
    assert all(S[i][j] == 0 for i in range(3) for j in range(3) if i != j), "response not diagonal"
    s = [S[0][0], S[1][1], S[2][2]]
    o = sorted(range(3), key=lambda i: s[i]); x, y, z = (s[i] for i in o); d = sum(s) / 3
    if z != x:
        K = swap(K, o[0], o[2], o[1], (d - x) / (z - x), side)
        K = swap(K, o[1], o[2], o[0], Fr(1, 2), side)
    return K

def crystal():
    K = [[Fr(int(i == j)) * W[i] for j in range(6)] for i in range(6)]
    z = [1, 1, 1, 0, 0, 0]; h = [1, -1, 0, 0, 0, 0]
    for i in range(6):
        for j in range(6):
            K[i][j] += Fr(z[i] * h[j] + h[i] * z[j], 3)
    return K

def froot(K, n, a_exact):
    U = jump_basis(n); Ut = transpose(U)
    G = matmul(U, matmul(inv(matmul(Ut, matmul(K, U))), Ut))
    Wm = [[Fr(W[i]) * int(i == j) for j in range(6)] for i in range(6)]
    KG = matmul(K, G); WG = matmul(Wm, G)
    KGK = matmul(KG, K); KGW = matmul(KG, Wm); WGK = matmul(WG, K); WGW = matmul(WG, Wm)
    c0 = [[K[i][j] - KGK[i][j] for j in range(6)] for i in range(6)]
    c1 = [[-Wm[i][j] + WGK[i][j] + KGW[i][j] for j in range(6)] for i in range(6)]
    c2 = [[-WGW[i][j] for j in range(6)] for i in range(6)]
    FJ = lambda x: hydro(c0) + hydro(c1) * x + hydro(c2) * x * x
    cD = [trace(M) - hydro(M) for M in (c0, c1, c2)]
    FD = lambda x: cD[0] + cD[1] * x + cD[2] * x * x
    assert FJ(a_exact) == 0, "hydrostatic root is not the Hill value"
    assert hydro(c0) > 0 and hydro(c2) < 0 and a_exact > 0
    assert cD[0] > 0 and cD[2] < 0
    discrim = cD[1]**2 - 4*cD[0]*cD[2]
    radical = Fr(isqrt(discrim.numerator), isqrt(discrim.denominator))
    if radical**2 == discrim:
        root = (-cD[1] - radical) / (2*cD[2])
        return root, root
    lo, hi = Fr(0), Fr(1)
    while FD(hi) > 0:
        hi *= 2
    while not lo or hi - lo > Fr(1, 10 ** 10):
        mid = (lo + hi) / 2
        if FD(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert FD(lo) > 0 and FD(hi) <= 0
    return lo, hi

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'endpoint_example.json')))
    C = crystal()
    aV = hydro(C)
    Ci = inv(C); aR = 1 / (sum(Ci[i][j] for i in range(3) for j in range(3)) / 3)
    print("3 kappa_V =", aV, "   3 kappa_R =", aR)
    ends = {}
    ok = True
    for st in data['structures']:
        side, eta = st['side'], st['eta']
        assert side in (-1,1) and eta in (-1,1)
        assert any(st['quat']) and any(st['axis']) and any(st['root_normal'])
        assert 0 <= Fr(*st['theta']) <= 1
        a0 = aV if side > 0 else aR
        K = rotate(C, quat_rot(st['quat']))
        K = twin(K, st['axis'], Fr(*st['theta']), side)
        K = pipe(K, side)
        t = [sum(K[i][j] * ONE[j] for j in range(6)) for i in range(6)]
        exact = (t == [a0, a0, a0, 0, 0, 0])
        lo, hi = froot(K, st['root_normal'], a0)
        ends[(side, eta)] = (lo, hi)
        ok &= exact
        print("side %+d eta %+d: A e = a_H e exactly: %s;  shear root 2mu in [%.10f, %.10f]" % (side, eta, exact, float(lo), float(hi)))
    ok &= all(CHECKS)
    print("all %d layer jump conditions exact: %s" % (len(CHECKS), all(CHECKS)))
    P = 10 ** 7
    for side, name, a0 in ((1, "kappa_V", aV), (-1, "kappa_R", aR)):
        blo = ends[(side, 1)][1]; bhi = ends[(side, -1)][0]
        lo_i = -((-(blo / 2) * P).__floor__()); hi_i = ((bhi / 2) * P).__floor__()
        ok &= lo_i <= hi_i
        print("at the exact bulk %s = %s every shear in [0.%07d, 0.%07d] is attainable" % (name, a0 / 3, lo_i, hi_i))
    print("ALL CHECKS PASSED" if ok else "FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
