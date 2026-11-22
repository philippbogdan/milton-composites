# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy"]
# ///
"""Plan one patch certificate: a polynomial family of profiles on a rectangle of the plane of disk laws.

The family is p(s1, s2) = sum c[k1][k2] T_k1(s1) T_k2(s2) on [-1,1]^2, with f = f_c + h1 s1 and r = r_c + h2 s2.
The coefficients are fitted to collocation solutions (Astra's solid_profile.BoundaryGrid, double precision) on a
tensor grid of Chebyshev points and rounded to rationals with denominator 2^90, so the family is an exact
polynomial.  Nothing here is part of a proof: iv_node.py and iv2_check.py check whatever family they are given.

usage: iv2_plan.py OUT.json F_C H1 R_C H2 [--deg M1 M2] [--nodes N1 N2] [--modes 76] [--colloc 768] [--strip 21/20]
                   [--settings JSON] [--cauchy LIST]"""
import sys, os, json, argparse
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
from fractions import Fraction as F
import numpy as np
from numpy.polynomial import chebyshev as C
from solid_profile import BoundaryGrid

ap = argparse.ArgumentParser()
ap.add_argument("out"); ap.add_argument("f_c"); ap.add_argument("h1"); ap.add_argument("r_c"); ap.add_argument("h2")
ap.add_argument("--deg", nargs=2, type=int, default=[9, 9])
ap.add_argument("--nodes", nargs=2, type=int, default=[64, 64])
ap.add_argument("--modes", type=int, default=76)
ap.add_argument("--colloc", type=int, default=768)
ap.add_argument("--strip", default="21/20")
ap.add_argument("--settings", default="{}")
ap.add_argument("--cauchy", default="2,3,4,5,6,7,8,10,12,16,20,40,80")
args = ap.parse_args()
F_C, H1, R_C, H2 = F(args.f_c), F(args.h1), F(args.r_c), F(args.h2)
MODES = args.modes
M1, M2 = args.deg
grids = {}


def solve(f, r, start):
    if f not in grids:
        grids[f] = BoundaryGrid(f, MODES, args.colloc, 32)
    grid = grids[f]
    c = start.copy()
    err = None
    for it in range(40):
        res, jac = grid.evaluate(c, r, jacobian=True)
        err = abs(res).max()
        if err < 3e-15 or (it > 4 and err < 2e-14):
            break
        step = np.linalg.solve(jac, res)
        for level in range(30):
            trial = c - step * 2.0 ** (-level)
            try:
                tr, _ = grid.evaluate(trial, r)
            except ValueError:
                continue
            if abs(tr).max() < err or level > 8:
                c = trial
                break
    return c, grid.delta, err


def first_solution(f, r):
    start = min(r, 0.03)
    c = np.zeros(MODES + 1)
    c[1] = np.sqrt(start / 3)
    c[0] = np.sqrt(1 - c[1] ** 2 / 2)
    for target in np.linspace(start, r, 1 + int(np.ceil((r - start) / 0.05))):
        c, _, _ = solve(f, target, c)
    return c


n1, n2 = M1 + 4, M2 + 4
sg1 = np.cos((2 * np.arange(1, n1 + 1) - 1) * np.pi / (2 * n1))[::-1]
sg2 = np.cos((2 * np.arange(1, n2 + 1) - 1) * np.pi / (2 * n2))[::-1]
b = 1 / (4 * F_C)                                          # the fixed lattice scale: delta^2 = f_c / pi
delta_fixed = float(np.sqrt(float(F_C) / np.pi))
c0 = first_solution(float(F_C), float(R_C))
X = np.zeros((n1, n2, MODES + 1))
errs = []
i_mid, j_mid = n1 // 2, n2 // 2
col = {}
# the middle row in f first (from the centre outwards), then each column in r from the middle row outwards
start = c0
for i in sorted(range(n1), key=lambda i: abs(i - i_mid)):
    f = float(F_C) + float(H1) * sg1[i]
    r = float(R_C) + float(H2) * sg2[j_mid]
    near = min(col, key=lambda k: abs(k - i)) if col else None
    c, delta, err = solve(f, r, col[near] if near is not None else start)
    col[i] = c
for i in range(n1):
    f = float(F_C) + float(H1) * sg1[i]
    prev = {j_mid: col[i]}
    for j in sorted(range(n2), key=lambda j: abs(j - j_mid)):
        r = float(R_C) + float(H2) * sg2[j]
        near = min(prev, key=lambda k: abs(k - j))
        c, delta, err = solve(f, r, prev[near])
        prev[j] = c
        errs.append(err)
        X[i, j] = c * delta / delta_fixed
# tensor Chebyshev fit: along s2 for every s1, then along s1
A2 = C.chebfit(sg2, X.transpose(1, 0, 2).reshape(n2, -1), M2).reshape(M2 + 1, n1, MODES + 1)      # (k2, i, mode)
cheb = C.chebfit(sg1, A2.transpose(1, 0, 2).reshape(n1, -1), M1).reshape(M1 + 1, M2 + 1, MODES + 1)  # (k1, k2, mode)
V1 = C.chebvander(sg1, M1); V2 = C.chebvander(sg2, M2)
fit_err = abs(np.einsum("ia,jb,abm->ijm", V1, V2, cheb) - X).max()
weights = 1 + 4 * np.arange(MODES + 1)
cn = (abs(cheb) * weights).sum(axis=2)
print("centre f=%.5f r=%.5f  half-widths %.5f %.5f  collocation residuals <= %.1e  fit error %.1e" % (float(F_C), float(R_C), float(H1), float(H2), max(errs), fit_err))
print("X-norms of c[k1][0]:", " ".join("%.1e" % x for x in cn[:, 0]))
print("X-norms of c[0][k2]:", " ".join("%.1e" % x for x in cn[0, :]))
print("largest X-norm in the last row / column: %.1e %.1e" % (cn[-1, :].max(), cn[:, -1].max()))
CDEN = 1 << 90
cheb_int = [[[int(round(float(v) * CDEN)) for v in vec] for vec in row] for row in cheb]
NDEN = 1 << 24


def node_list(n):
    return ["%d/%d" % (int(round(np.cos((2 * j - 1) * np.pi / (2 * n)) * NDEN)), NDEN) for j in range(1, n + 1)]


spec = dict(b=str(b), strip=args.strip, settings=json.loads(args.settings), cauchy=[int(x) if "/" not in x else x for x in args.cauchy.split(",")],
            grid=dict(sigma1=node_list(args.nodes[0]), sigma2=node_list(args.nodes[1])), inverse=None,
            family2=dict(f_c=str(F_C), h1=str(H1), r_c=str(R_C), h2=str(H2), degrees=[M1, M2], modes=MODES, cheb_int=cheb_int, cheb_den=str(CDEN)),
            info=dict(fit_error=float(fit_err), collocation=float(max(errs)), cn=cn.tolist()))
json.dump(spec, open(args.out, "w"))
print("wrote %s: %d x %d nodes, degrees %d x %d" % (args.out, args.nodes[0], args.nodes[1], M1, M2))
