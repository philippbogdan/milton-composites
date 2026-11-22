"""Richer rational exact-Hill-bulk families: leaf = pipe( twin_k( ... twin_1(C_R) ) ) with k free twins,
optionally two such leaves laminated freely (still exact, both have isotropic response), root (F)."""
from pathlib import Path
import numpy as np, sys, pickle
from multiprocessing import Pool
from elas import laminate, rot6, e_h, hill, quat_rot
from endpoint2 import twin
from endpoint3 import pipe
from froot import froot_objective
from lamtree import lbfgs

def leaf(C, p, side, k):
    q = p[:4] / np.linalg.norm(p[:4])
    R = rot6(quat_rot(q)); M = R @ C @ R.T
    for i in range(k):
        w = p[4 + 4 * i:7 + 4 * i]; th = 1 / (1 + np.exp(-p[7 + 4 * i]))
        M = twin(M, w, th, side)
    return pipe(M, side)

def value(C, p, side, eta, k, nleaf):
    npl = 4 + 4 * k
    if nleaf == 1:
        A = leaf(C, p[:npl], side, k); rest = p[npl:]
    else:
        A1 = leaf(C, p[:npl], side, k); A2 = leaf(C, p[npl:2 * npl], side, k)
        rest = p[2 * npl:]
        th = 1 / (1 + np.exp(-rest[3]))
        A = laminate([A1, A2], [1 - th, th], rest[:3]); rest = rest[4:]
    g, G, dn, (xJ, xD) = froot_objective(A, rest[:3], 0.0, 1.0, 1, eta)
    return g, xJ, xD, A

def run(args):
    C, side, eta, k, nleaf, seed = args
    rng = np.random.default_rng(seed)
    npar = nleaf * (4 + 4 * k) + (4 if nleaf == 2 else 0) + 3
    x0 = rng.normal(size=npar)
    def fg(x):
        f0 = value(C, x, side, eta, k, nleaf)[0]
        g = np.zeros(npar); h = 1e-6
        for j in range(npar):
            xp = x.copy(); xp[j] += h; xm = x.copy(); xm[j] -= h
            g[j] = (value(C, xp, side, eta, k, nleaf)[0] - value(C, xm, side, eta, k, nleaf)[0]) / (2 * h)
        return f0, g
    try:
        x, f = lbfgs(fg, x0, maxit=300)
        g, xJ, xD, A = value(C, x, side, eta, k, nleaf)
        return side, eta, k, nleaf, seed, xD, xJ, x
    except Exception as ex:
        return side, eta, k, nleaf, seed, np.nan, np.nan, None

if __name__ == "__main__":
    from crystals import CRYSTALS
    name = sys.argv[1]; seeds = int(sys.argv[2])
    C0 = CRYSTALS[name](); sc = np.linalg.eigvalsh(C0).max(); C = C0 / sc
    aV, aR, bV, bR = hill(C)
    configs = [(1, 1), (2, 1), (1, 2)]
    jobs = [(C, side, eta, k, nl, s) for side in (1, -1) for eta in (1, -1) for (k, nl) in configs for s in range(seeds)]
    with Pool(30) as p:
        res = p.map(run, jobs, chunksize=1)
    pickle.dump(dict(C=C, scale=sc, res=res), (Path(__file__).parent / f'endpoint4_{name}.pkl').open('wb'))
    for side in (1, -1):
        for (k, nl) in configs:
            rr = [r for r in res if r[0] == side and r[2] == k and r[3] == nl and np.isfinite(r[5])]
            lo = min(r[5] for r in rr if r[1] == 1); hi = max(r[5] for r in rr if r[1] == -1)
            print(f"{name} {'Voigt' if side>0 else 'Reuss'}: twins={k} leaves={nl}: m in [{lo/2*sc:.6f}, {hi/2*sc:.6f}]", flush=True)
