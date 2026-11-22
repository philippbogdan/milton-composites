"""Exact-Hill-bulk structures built from RATIONAL operations only (so that they can be verified in
exact arithmetic): for a tensor M in the laboratory frame,
   pipe(M) = swap2( swap1( twin_{e2,1/2}( twin_{e1,1/2}(M) ) ) )
The two coordinate half-turn twins make the hydrostatic response matrix diagonal; the two coordinate
swaps (CONSTRUCTIONS.md) make it isotropic.  Leaf material: pipe( twin(C_R, w, theta) ) with free
rotation R, axis w and fraction theta; root: construction (F) with a free normal."""
from pathlib import Path
import numpy as np, sys, pickle
from multiprocessing import Pool
from elas import laminate, rot6, to_mat, e_h, D6, hill, quat_rot
from endpoint2 import resp, halfturn, twin
from froot import froot_objective
from lamtree import lbfgs

E3 = np.eye(3)
def swap_axes(M, i, j, k, theta, side):
    w = E3[i] + E3[j]
    Q = rot6(halfturn(w))
    n = E3[k] if side > 0 else w
    return laminate([M, Q @ M @ Q.T], [1 - theta, theta], n)

def pipe(M, side):
    M = twin(M, E3[0], 0.5, side)
    M = twin(M, E3[1], 0.5, side)
    s = np.diag(resp(M, side)).copy()
    o = np.argsort(s); x, y, z = s[o]; d = s.mean()
    if z - x > 1e-14:
        M = swap_axes(M, o[0], o[2], o[1], (d - x) / (z - x), side)
        M = swap_axes(M, o[1], o[2], o[0], 0.5, side)
    return M

def leaf(C, p, side):
    q = p[:4] / np.linalg.norm(p[:4])
    R = rot6(quat_rot(q))
    th = 1 / (1 + np.exp(-p[7]))
    return pipe(twin(R @ C @ R.T, p[4:7], th, side), side)

def value(C, p, side, eta):
    A = leaf(C, p[:8], side)
    g, G, dn, (xJ, xD) = froot_objective(A, p[8:11], 0.0, 1.0, 1, eta)
    return g, xJ, xD, A

def run(args):
    C, side, eta, seed = args
    rng = np.random.default_rng(seed)
    x0 = rng.normal(size=11)
    def fg(x):
        f0 = value(C, x, side, eta)[0]
        g = np.zeros(11); h = 1e-6
        for k in range(11):
            xp = x.copy(); xp[k] += h; xm = x.copy(); xm[k] -= h
            g[k] = (value(C, xp, side, eta)[0] - value(C, xm, side, eta)[0]) / (2 * h)
        return f0, g
    try:
        x, f = lbfgs(fg, x0, maxit=400)
        g, xJ, xD, A = value(C, x, side, eta)
        return side, eta, seed, xD, xJ, np.abs(A @ e_h - xJ * e_h).max(), x
    except Exception as ex:
        return side, eta, seed, np.nan, np.nan, np.nan, None

if __name__ == "__main__":
    from crystals import CRYSTALS
    name = sys.argv[1]; seeds = int(sys.argv[2])
    C0 = CRYSTALS[name](); sc = np.linalg.eigvalsh(C0).max(); C = C0 / sc
    aV, aR, bV, bR = hill(C)
    jobs = [(C, side, eta, s) for side in (1, -1) for eta in (1, -1) for s in range(seeds)]
    with Pool(30) as p:
        res = p.map(run, jobs, chunksize=1)
    pickle.dump(dict(C=C, scale=sc, res=res), (Path(__file__).parent / f'endpoint3_{name}.pkl').open('wb'))
    for side in (1, -1):
        a0 = aV if side > 0 else aR
        rr = [r for r in res if r[0] == side and np.isfinite(r[3])]
        lo = min(r[3] for r in rr if r[1] == 1); hi = max(r[3] for r in rr if r[1] == -1)
        print(f"{name} exact {'Voigt' if side>0 else 'Reuss'} bulk k={a0/3*sc:.6f}: rational-pipeline m in [{lo/2*sc:.6f}, {hi/2*sc:.6f}]  bulk dev {max(abs(r[4]-a0) for r in rr):.1e} eigvec dev {max(r[5] for r in rr):.1e}")
