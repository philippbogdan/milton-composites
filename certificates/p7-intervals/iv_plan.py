# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy"]
# ///
"""Plan one interval certificate: a polynomial family of profiles on a parameter interval, and its nodes.

The family is p(sigma) = sum_k c_k T_k(sigma), sigma in [-1, 1], s = s_c + h sigma, where s parametrizes a straight
path (f(s), r(s)) in the plane of disk laws.  The coefficients c_k are vectors of cosine coefficients of the radius in
units of a fixed lattice scale delta = 1/(2 sqrt(pi b)); they are fitted to collocation solutions (Astra's
solid_profile.BoundaryGrid, double precision) and then rounded to rationals, so the family is an exact polynomial.
Nothing here is part of a proof: iv_node.py and iv_check.py check whatever family they are given.

usage: iv_plan.py OUT.json S_C H  [--path F0 F1 R0 R1] [--deg 10] [--nodes 96] [--modes 76] [--colloc 768]
                  [--strip 21/20] [--start PROFILE.json]
       S_C, H and the path coefficients are rationals p/q;  f(s) = F0 + F1 s,  r(s) = R0 + R1 s
       (default path: the optimal curve of (-15+i, 1+i):  f = s,  r = 65/96 - 5 s/6)."""
import sys, os, json, argparse
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
from fractions import Fraction as F
import numpy as np
from numpy.polynomial import chebyshev as C
from solid_profile import BoundaryGrid

ap = argparse.ArgumentParser()
ap.add_argument("out"); ap.add_argument("s_c"); ap.add_argument("h")
ap.add_argument("--path", nargs=4, default=["0", "1", "65/96", "-5/6"])
ap.add_argument("--deg", type=int, default=10)
ap.add_argument("--nodes", type=int, default=96)
ap.add_argument("--modes", type=int, default=76)
ap.add_argument("--colloc", type=int, default=768)
ap.add_argument("--strip", default="21/20")
ap.add_argument("--settings", default="{}")
ap.add_argument("--cauchy", default="7,8,10,12,16,20,40,80")
ap.add_argument("--start", default=None)
args = ap.parse_args()
S_C, H = F(args.s_c), F(args.h)
F0, F1, R0, R1 = [F(x) for x in args.path]
f_of = lambda s: F0 + F1 * s
r_of = lambda s: R0 + R1 * s
MODES = args.modes
GRID = 10 ** 30                                           # node profiles are rounded to multiples of 1/GRID


def solve(f, r, start, colloc):
    """Newton for the collocation equations at (f, r) from a starting vector of coefficients (mean square one)."""
    grid = BoundaryGrid(f, MODES, colloc, 32)
    c = start.copy()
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
    """a solution at (f, r) by continuation in r from a small ratio, as in solid_profile.compute_profile"""
    start = min(r, 0.03)
    c = np.zeros(MODES + 1)
    c[1] = np.sqrt(start / 3)
    c[0] = np.sqrt(1 - c[1] ** 2 / 2)
    for target in np.linspace(start, r, 1 + int(np.ceil((r - start) / 0.05))):
        c, _, err = solve(f, target, c, args.colloc)
    return c


# ---- collocation solutions at the fit points -----------------------------------------------------------------------
nfit = 2 * (args.deg + 1)
sig_fit = np.cos((2 * np.arange(1, nfit + 1) - 1) * np.pi / (2 * nfit))[::-1]
order = np.argsort(abs(sig_fit))                           # from the centre outwards, each from its nearest solved neighbour
if args.start and os.path.exists(args.start):
    c = np.array(json.load(open(args.start))["c"])
else:
    c = first_solution(float(f_of(S_C)), float(r_of(S_C)))
c_centre, delta_c, err = solve(float(f_of(S_C)), float(r_of(S_C)), c, args.colloc)
# the fixed lattice scale: that of the centre solution, rounded
b = F(1 / (4 * np.pi * delta_c ** 2)).limit_denominator(10 ** 12)
delta_fixed = 1 / (2 * np.sqrt(np.pi * float(b)))
sols = {}
errs = []
for i in order:
    s = float(S_C) + float(H) * sig_fit[i]
    near = min(sols, key=lambda k: abs(sig_fit[k] - sig_fit[i])) if sols else None
    start = sols[near][0] if near is not None else c_centre
    c, delta, err = solve(float(f_of(F(s))), float(r_of(F(s))), start, args.colloc)
    sols[i] = (c, delta)
    errs.append(err)
X = np.array([sols[i][0] * sols[i][1] / delta_fixed for i in range(nfit)])        # radius coefficients in units of the fixed scale
cheb = C.chebfit(sig_fit, X, args.deg)                     # (deg + 1) x (MODES + 1)
fit_err = abs(C.chebval(sig_fit, cheb).T - X).max()
weights = 1 + 4 * np.arange(MODES + 1)
cnorm = [float((weights * abs(cheb[k])).sum()) for k in range(args.deg + 1)]
print("centre f=%.6f r=%.6f  b=%s  collocation residuals <= %.1e  fit error %.1e" % (float(f_of(S_C)), float(r_of(S_C)), b, max(errs), fit_err))
print("X-norms of the Chebyshev coefficients:", " ".join("%.2e" % x for x in cnorm))

# ---- the exact family and its nodes ----------------------------------------------------------------------------------
CDEN = 2 ** 90
cheb_exact = [[F(int(round(float(v) * CDEN)), CDEN) for v in row] for row in cheb]


def family(sigma):
    """p(sigma) exactly, by Clenshaw's recurrence in rationals"""
    out = []
    n = len(cheb_exact) - 1
    for j in range(MODES + 1):
        b1 = b2 = F(0)
        for k in range(n, 0, -1):
            b1, b2 = 2 * sigma * b1 - b2 + cheb_exact[k][j], b1
        out.append(sigma * b1 - b2 + cheb_exact[0][j])
    return out


N = args.nodes
NDEN = 2 ** 24
nodes = []
for j in range(1, N + 1):
    sigma = F(int(round(np.cos((2 * j - 1) * np.pi / (2 * N)) * NDEN)), NDEN)
    s = S_C + H * sigma
    exact = family(sigma)
    rounded = [F(int(round(v * GRID)), GRID) for v in exact]
    nodes.append(dict(sigma="%d/%d" % (sigma.numerator, sigma.denominator), s="%d/%d" % (s.numerator, s.denominator),
                      area=str(4 * b * f_of(s)), ratio=str(r_of(s)), coeffs=[str(v) for v in rounded]))
spec = dict(b=str(b), strip=args.strip, settings=json.loads(args.settings), cauchy=[int(x) if "/" not in x else x for x in args.cauchy.split(",")],
            nodes=nodes, inverse=None, save_inverse=False,
            family=dict(s_c=str(S_C), h=str(H), path=[str(F0), str(F1), str(R0), str(R1)], degree=args.deg, modes=MODES,
                        grid=str(GRID), cheb=[[str(v) for v in row] for row in cheb_exact]),
            info=dict(fit_error=float(fit_err), collocation=float(max(errs)), cnorm=cnorm))
json.dump(spec, open(args.out, "w"))
json.dump(dict(c=[float(v) for v in c_centre]), open(args.out.replace(".json", "_centre.json"), "w"))
print("wrote %s: %d nodes, degree %d, %d modes" % (args.out, N, args.deg, MODES))
