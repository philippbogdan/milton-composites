#!/usr/bin/env python3
"""Exact verification (fractions only, standard library) of second-order laminate constructions for
cubic crystals  C = a J + p D + h K,  K = P_d - 2D/5  (|K|^2 = 6/5),  r = p/(a+2p) in (0, 1/2).

Second-order coefficient:  2 mu_min = p - (6 h^2/(25 p)) gamma(r) + O(h^3).
Each tree T in so2_trees.json (integer quaternions for the leaf orientations, integer layer normals,
rational fractions of the second branch) has the exact value
      gamma_T(r) = (5/6) * sum_nodes  w theta(1-theta) [ 2|D.n|^2/|n|^2 + (3r-2)|D:(nn)|^2/|n|^4 ]
                 = alpha_T + beta_T r,
with D the difference of the mean markers of the two branches, and gamma(r) >= gamma_T(r) for every r.
Reference values:  G_M(r) = max(4/7+3r/7, 1/2+3r/4)  (constructions of WEAK_CUBIC.md, (37)),
                   upper(r) = max_j (m_j + 3 v_j r)     (polarization bound (17) = second-moment bound).
"""
import json, os, sys
from fractions import Fraction as Fr

def quat_rot(q):
    w, x, y, z = map(Fr, q); s = w * w + x * x + y * y + z * z
    R = [[w*w + x*x - y*y - z*z, 2*(x*y - z*w), 2*(x*z + y*w)],
         [2*(x*y + z*w), w*w - x*x + y*y - z*z, 2*(y*z - x*w)],
         [2*(x*z - y*w), 2*(y*z + x*w), w*w - x*x - y*y + z*z]]
    return [[v / s for v in row] for row in R]

IDX = [(i, j, k, l) for i in range(3) for j in range(i, 3) for k in range(j, 3) for l in range(k, 3)]
def g4(T, i, j, k, l):
    return T[tuple(sorted((i, j, k, l)))]

def marker(q):
    R = quat_rot(q)
    return {idx: sum(R[idx[0]][m] * R[idx[1]][m] * R[idx[2]][m] * R[idx[3]][m] for m in range(3)) for idx in IDX}

def comb(T1, T2, a, b):
    return {idx: a * T1[idx] + b * T2[idx] for idx in IDX}

def qparts(D, n):
    nn = sum(Fr(v) * v for v in n)
    s1 = Fr(0)
    for i in range(3):
        for k in range(3):
            for l in range(k, 3):
                v = sum(g4(D, i, j, k, l) * n[j] for j in range(3))
                s1 += v * v * (1 if k == l else 2)
    s2 = Fr(0)
    for k in range(3):
        for l in range(k, 3):
            v = sum(g4(D, i, j, k, l) * n[i] * n[j] for i in range(3) for j in range(3))
            s2 += v * v * (1 if k == l else 2)
    return s1 / nn, s2 / (nn * nn)

def tree_value(t):
    den = t['den']
    nl = len(t['quats'])
    assert nl >= 2 and nl & (nl - 1) == 0 and len(t['normals']) == nl - 1 == len(t['fractions'])
    assert all(any(q) for q in t['quats']) and all(any(n) for n in t['normals'])
    level = [(marker(q), Fr(0), Fr(0)) for q in t['quats']]
    off = 0
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            (m1, a1, b1), (m2, a2, b2) = level[i], level[i + 1]
            th = Fr(t['fractions'][off], den); n = t['normals'][off]; off += 1
            assert 0 <= th <= 1
            s1, s2 = qparts(comb(m1, m2, Fr(1), Fr(-1)), n)
            c = th * (1 - th)
            nxt.append((comb(m1, m2, 1 - th, th), c * (2 * s1 - 2 * s2) + (1 - th) * a1 + th * a2,
                        c * 3 * s2 + (1 - th) * b1 + th * b2))
        level = nxt
    return Fr(5, 6) * level[0][1], Fr(5, 6) * level[0][2]

M_J = [Fr(16, 35), Fr(1, 2), Fr(4, 7), Fr(1, 2), Fr(0)]; V_J = [Fr(12, 35), Fr(2, 7), Fr(1, 7), Fr(0), Fr(0)]

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, 'so2_trees.json')))
    maxd = int(sys.argv[1]) if len(sys.argv) > 1 else 99
    vals = []
    for t in data['trees']:
        if t['depth'] > maxd:
            continue
        a, b = tree_value(t)
        vals.append((a, b, len(t['quats'])))
    print("trees evaluated exactly:", len(vals))
    P = 10 ** 6
    ok = True
    print("    r      G_M (37)    certified gamma >=   (leaves)   upper bound max_j ghat_j   fraction reached")
    for r in [Fr(1, 6), Fr(1, 5), Fr(1, 4), Fr(7, 24), Fr(1, 3), Fr(4, 9), Fr(1, 2)]:
        best = max(vals, key=lambda v: v[0] + v[1] * r)
        g = best[0] + best[1] * r
        GM = max(Fr(4, 7) + 3 * r / 7, Fr(1, 2) + 3 * r / 4)
        up = max(m + 3 * v * r for m, v in zip(M_J, V_J))
        ok &= g <= up
        gi = (g * P).__floor__()
        print("  %-6s  %.6f    0.%06d            %4d       %.6f                  %.4f%s" %
              (r, float(GM), gi, best[2], float(up), float(g / up), "   improves (37)" if g > GM else ""))
    # exact set of r in [1/6, 1/2] where some tree strictly exceeds G(r) = max(4/7+3r/7, 1/2+3r/4):
    # for each tree both inequalities are linear in r, so its improvement set is an interval.
    ivs = []
    for (a, b, nl) in vals:
        lo, hi = Fr(1, 6), Fr(1, 2); feasible = True
        for (a0, b0) in ((Fr(4, 7), Fr(3, 7)), (Fr(1, 2), Fr(3, 4))):      # need (a-a0) + (b-b0) r > 0
            A, B = a - a0, b - b0
            if B > 0:
                lo = max(lo, -A / B)
            elif B < 0:
                hi = min(hi, -A / B)
            elif A <= 0:
                feasible = False
        if feasible and lo < hi:
            ivs.append((lo, hi))
    ivs.sort()
    # connected component of the union that reaches 1/2 (open intervals; overlap required to merge)
    comp_lo = None
    cur_lo, cur_hi = None, None
    for lo, hi in ivs:
        if cur_hi is None or lo >= cur_hi:
            cur_lo, cur_hi = lo, hi
        else:
            cur_hi = max(cur_hi, hi)
        if cur_hi >= Fr(1, 2):
            comp_lo = cur_lo if comp_lo is None else min(comp_lo, cur_lo); break
    if comp_lo is not None:
        up_i = -((-comp_lo * P).__floor__())
        print("the trees strictly improve on G(r) for every r with %d/10^6 <= r < 1/2  (exact threshold r0 < %d/10^6; 1/6 = 0.166666...)" % (up_i, up_i))
        print("   (at r = 1/2 itself the comparison is the limit r -> 1/2; the open interval is what is certified)")
    print("ALL CHECKS PASSED" if ok else "FAILED (a tree exceeds the upper bound)")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
