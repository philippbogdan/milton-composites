"""Inner (attainable) estimates of the four support functions from optimised laminate trees.

For each sign choice (eps,eta) and weight r, minimise  r*e:A^eps e + Tr(D A^eta)  (plain root)
or  r*xJ^eps + 5*xD^eta  (self-consistent root F) over trees.  Every record stores
(x, y) = (hydrostatic observable, 5*shear observable) of an attainable tensor, so that
H_{eps,eta}(r) <= r x + y for every r >= 0.
"""
import numpy as np, sys, time, pickle
from multiprocessing import Pool
from elas import e_h, D6
from lamtree import optimise
from froot import optimise_F

_C = None
def _init(C):
    global _C
    _C = C

def _job(args):
    eps, eta, r, depth, root, seed = args
    try:
        if root == 'F':
            x, f, T, (xJ, xD) = optimise_F(_C, depth, r, 5.0, eps, eta, seed, maxit=3000)
            return dict(eps=eps, eta=eta, r=r, depth=depth, root=root, seed=seed, f=f, x=xJ ** eps, y=5 * xD ** eta, par=x)
        else:
            x, f, T = optimise(_C, depth, r, 5.0, eps, eta, seed, maxit=3000)
            A, _ = T.forward(x)
            Ai = np.linalg.inv(A)
            xx = e_h @ (A if eps > 0 else Ai) @ e_h
            yy = np.sum(D6 * (A if eta > 0 else Ai))
            return dict(eps=eps, eta=eta, r=r, depth=depth, root=root, seed=seed, f=f, x=xx, y=yy, par=x)
    except Exception as ex:
        return dict(eps=eps, eta=eta, r=r, depth=depth, root=root, seed=seed, f=np.inf, x=np.nan, y=np.nan, par=None, err=str(ex))

def cloud(C, rs, depths=(3,), roots=('P', 'F'), seeds=4, procs=30):
    jobs = [(eps, eta, r, d, root, s) for eps in (1, -1) for eta in (1, -1) for r in rs for d in depths for root in roots for s in range(seeds)]
    with Pool(procs, initializer=_init, initargs=(C,)) as p:
        res = p.map(_job, jobs, chunksize=1)
    return [r for r in res if np.isfinite(r['f'])]

def hull_edge(pts, xa):
    """min { sum l_i y_i : sum l_i x_i <= xa, l in simplex } for points (x_i,y_i); inf if infeasible."""
    pts = np.asarray(pts)
    ok = pts[pts[:, 0] <= xa + 1e-15]
    if len(ok) == 0:
        return np.inf
    best = ok[:, 1].min()
    hi = pts[pts[:, 0] > xa]
    # pairs straddling xa
    for (x1, y1) in ok:
        if len(hi):
            lam = (xa - x1) / (hi[:, 0] - x1)
            vals = (1 - lam) * y1 + lam * hi[:, 1]
            best = min(best, vals.min())
    return best

def inner_interval(recs, a):
    """Attainable shear interval (b_lo, b_hi) at a=3k implied by the cloud via (23)-(24); may be empty."""
    edges = {}
    for eta in (1, -1):
        e = []
        for eps in (1, -1):
            pts = [(r['x'], r['y']) for r in recs if r['eps'] == eps and r['eta'] == eta]
            e.append(hull_edge(pts, a ** eps))
        edges[eta] = max(e)
    return edges[1] / 5, 5 / edges[-1]
