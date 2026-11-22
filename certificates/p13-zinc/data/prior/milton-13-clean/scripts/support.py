"""Second-moment (translation) support values on a grid of weights, in parallel.

HT[eps,eta](r) := sup_T (sqrt r,1) Q(T) (sqrt r,1)^T  <=  r a^eps + 5 b^eta   for every attainable (a,b).
Outer shear interval at bulk a:  5 b >= max_{eps,r} HT[eps,+](r) - r a^eps,
                                 5/b >= max_{eps,r} HT[eps,-](r) - r a^eps.
"""
import numpy as np, sys, time
from multiprocessing import Pool
from translation import energy_test

_C = None
def _init(C):
    global _C
    _C = C
def _job(args):
    eps, eta, r, tmax = args
    val, Q = energy_test(_C, eps, eta, np.sqrt(r), 1.0, tmax=tmax)
    return eps, eta, r, val

def support_grid(C, rs, tmax=1e9, procs=30):
    jobs = [(eps, eta, r, tmax) for eps in (1, -1) for eta in (1, -1) for r in rs]
    with Pool(procs, initializer=_init, initargs=(C,)) as p:
        res = p.map(_job, jobs, chunksize=1)
    HT = {}
    for eps, eta, r, val in res:
        HT.setdefault((eps, eta), []).append((r, val))
    for k in HT:
        HT[k] = np.array(sorted(HT[k]))
    return HT

def outer_interval(HT, a):
    """(b_lo, b_hi) certified outer shear interval (b=2m) at a=3k from the grid."""
    lo = max(np.max(HT[(eps, 1)][:, 1] - HT[(eps, 1)][:, 0] * a ** eps) for eps in (1, -1)) / 5
    hi_inv = max(np.max(HT[(eps, -1)][:, 1] - HT[(eps, -1)][:, 0] * a ** eps) for eps in (1, -1)) / 5
    return lo, 1 / hi_inv

def default_rs(n=41, rmax=1e3):
    return np.concatenate([[0.0], np.geomspace(1e-3, rmax, n - 1)])
