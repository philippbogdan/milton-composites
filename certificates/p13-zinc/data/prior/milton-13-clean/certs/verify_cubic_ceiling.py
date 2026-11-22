#!/usr/bin/env python3
"""Exact verification (integers and fractions only, standard library) of a two-sided enclosure of the
COMPLETE second-moment (quadratic-certificate) lower bound on the shear modulus of isotropic
polycrystals of the cubic benchmark crystal with Kelvin stiffness diag(1,1,1,1/2,1/2,1/2).

Objects.  X = sum x[s,p] b_s (x) L_p, strain basis b_s = 11,22,33,23+32,13+31,12+21 and deviatoric
load basis L_p = 11-33, 22-33, 23+32, 13+31, 12+21.  The energy of five orthonormal deviatoric loads
is x^T (K (x) G) x with K = I_6 and G the Gram matrix of the L_p.  Invariant quadratic forms T_j are
complete Kronecker-delta contractions of X (x) X ("pairings" of the 8 index slots).

Dual certificate  : T = sum y_j T_j with  K(x)G - T > 0  and  T > 0 on the waves  n(.)v, n = e3
                    =>  every isotropic polycrystal has  10 m >= T(D).
Primal certificate: M > 0 (30x30), N > 0 (15x15) with  <T_j,M> - <T_j|waves,N> = T_j(D), j=1..7
                    =>  NO invariant quadratic certificate can prove more than 10 m >= <K(x)G, M>.
"""
import json, os, sys
from fractions import Fraction as Fr

def strain_basis():
    b = [[[0] * 3 for _ in range(3)] for _ in range(6)]
    b[0][0][0] = 1; b[1][1][1] = 1; b[2][2][2] = 1
    b[3][1][2] = b[3][2][1] = 1; b[4][0][2] = b[4][2][0] = 1; b[5][0][1] = b[5][1][0] = 1
    return b

def load_basis():
    L = [[[0] * 3 for _ in range(3)] for _ in range(5)]
    L[0][0][0] = 1; L[0][2][2] = -1
    L[1][1][1] = 1; L[1][2][2] = -1
    L[2][1][2] = L[2][2][1] = 1; L[3][0][2] = L[3][2][0] = 1; L[4][0][1] = L[4][1][0] = 1
    return L

B = strain_basis(); L = load_basis()
IDX = [(s, p) for s in range(6) for p in range(5)]

def tens(s, p, i, j, k, l):
    return B[s][i][j] * L[p][k][l]

def form_matrix(pairing):
    """Integer symmetric 30x30 matrix: contraction of (b_s (x) L_p) with (b_s' (x) L_q), symmetrised."""
    slot = [None] * 8
    for c, (a, b) in enumerate(pairing):
        slot[a] = slot[b] = c
    M = [[0] * 30 for _ in range(30)]
    nz = [[(i, j, k, l, tens(s, p, i, j, k, l)) for i in range(3) for j in range(3) for k in range(3)
           for l in range(3) if tens(s, p, i, j, k, l)] for (s, p) in IDX]
    for x in range(30):
        for y in range(30):
            tot = 0
            for (i, j, k, l, v) in nz[x]:
                for (i2, j2, k2, l2, w) in nz[y]:
                    idx = (i, j, k, l, i2, j2, k2, l2)
                    val = [None] * 4; ok = True
                    for pos in range(8):
                        c = slot[pos]
                        if val[c] is None:
                            val[c] = idx[pos]
                        elif val[c] != idx[pos]:
                            ok = False; break
                    if ok:
                        tot += v * w
            M[x][y] = tot
    return [[M[x][y] + M[y][x] for y in range(30)] for x in range(30)]

def posdef(A):
    """Exact positive definiteness of a symmetric Fraction matrix via fraction-free elimination."""
    n = len(A)
    den = 1
    for row in A:
        for v in row:
            den = den * v.denominator // __import__('math').gcd(den, v.denominator)
    M = [[int(v * den) for v in row] for row in A]
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                return False
    prev = 1
    for k in range(n):
        if M[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return True

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'cubic_ceiling.json')))
    forms = [form_matrix([tuple(pp) for pp in p]) for p in data['pairings']]
    # The invariant symmetric forms on V (x) V_D form a 7-dimensional space (V (x) V_D = spin 2 + (0+1+2+3+4),
    # multiplicities 1,1,2,1,1, so 1+1+3+1+1 = 7).  The seven contraction forms span it iff they are
    # linearly independent: exact Gram determinant.
    gram = [[Fr(sum(forms[a][i][j] * forms[b][i][j] for i in range(30) for j in range(30))) for b in range(7)] for a in range(7)]
    span = posdef(gram)
    print("seven invariant forms linearly independent (span all invariant forms):", span)
    G = [[sum(L[p][i][j] * L[q][i][j] for i in range(3) for j in range(3)) for q in range(5)] for p in range(5)]
    Lop = [[(G[p][q] if s == s2 else 0) for (s2, q) in IDX] for (s, p) in IDX]       # K = I_6
    # mean field D = sum_{pq} (G^-1)_{pq} L_p (x) L_q in coordinates x[s,q]
    # exact inverse of G by Gauss-Jordan
    n = 5; A = [[Fr(G[i][j]) for j in range(n)] + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[piv] = A[piv], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [vr - A[r][c] * vc for vr, vc in zip(A[r], A[c])]
    Gi = [row[n:] for row in A]
    coef = [[0] * 6 for _ in range(5)]
    coef[0][0] = 1; coef[0][2] = -1; coef[1][1] = 1; coef[1][2] = -1; coef[2][3] = 1; coef[3][4] = 1; coef[4][5] = 1
    xb = [sum(coef[p][s] * Gi[p][q] for p in range(5)) for (s, q) in IDX]
    cj = [sum(xb[i] * T[i][j] * xb[j] for i in range(30) for j in range(30)) for T in forms]
    widx = [s * 5 + p for s in (2, 3, 4) for p in range(5)]
    ok = span
    # ---------------- dual ----------------
    y = [Fr(a, b) for a, b in data['dual_y']]
    T = [[sum(y[k] * forms[k][i][j] for k in range(7)) for j in range(30)] for i in range(30)]
    d1 = posdef([[Fr(Lop[i][j]) - T[i][j] for j in range(30)] for i in range(30)])
    d2 = posdef([[T[widx[i]][widx[j]] for j in range(15)] for i in range(15)])
    lower = sum(y[k] * cj[k] for k in range(7)) / 10
    print("dual:   K(x)G - T > 0 :", d1, "   T > 0 on waves :", d2)
    print("        certified  m >= T(D)/10 =", lower, "=", float(lower))
    ok &= d1 and d2
    # ---------------- primal ----------------
    M = [[Fr(a, b) for a, b in row] for row in data['primal_M']]
    N = [[Fr(a, b) for a, b in row] for row in data['primal_N']]
    p1 = posdef(M); p2 = posdef(N)
    eqs = [sum(forms[k][i][j] * M[i][j] for i in range(30) for j in range(30))
           - sum(forms[k][widx[i]][widx[j]] * N[i][j] for i in range(15) for j in range(15)) - cj[k] for k in range(7)]
    p3 = all(e == 0 for e in eqs)
    upper = sum(Lop[i][j] * M[i][j] for i in range(30) for j in range(30)) / 10
    print("primal: M > 0 :", p1, "   N > 0 :", p2, "   7 moment equations exact :", p3)
    print("        no quadratic certificate exceeds  m >=", float(upper))
    ok &= p1 and p2 and p3
    print()
    print("ENCLOSURE of the complete second-moment bound m_quad:  %.12f <= m_quad <= %.12f" % (float(lower), float(upper)))
    lam = Fr(32103542, 10 ** 8)
    print("best certified laminate (Astra, ENERGY_BOUNDS.md (15)) lies in (0.32103542, 0.32103544);")
    print("certified ceiling of quadratic methods is below it by at least", float(lam - upper))
    ok &= (lower <= upper) and (upper < lam)
    print("ALL CHECKS PASSED" if ok else "FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
