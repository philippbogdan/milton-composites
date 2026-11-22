"""Deeper laminate trees with root (F) for the cubic benchmark, warm-started level by level:
a depth-(d+1) tree is initialised from two perturbed copies of the best depth-d tree."""
from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, time, pickle
from multiprocessing import Pool
from elas import cubic
from lamtree import Tree, lbfgs
from froot import froot_objective
C = cubic(1, 1, 0.5)

def fg_factory(T):
    def fg(x):
        A, cache = T.forward(x[:T.np_])
        g, dA, dn, _ = froot_objective(A, x[T.np_:], 0.0, 1.0, 1, 1)
        return g, np.concatenate([T.backward(x[:T.np_], cache, dA), dn])
    return fg

def grow(x, d, rng, noise):
    """Parameters of a depth d+1 tree whose two halves are copies of the depth-d tree x."""
    T = Tree(C, d); q, n, tau = T.unpack(x[:T.np_]); nr = x[T.np_:]
    T2 = Tree(C, d + 1)
    q2 = np.concatenate([q, q + noise * rng.normal(size=q.shape)])
    # node ordering is level by level: each level's nodes double
    n_lv = []; t_lv = []; off = 0
    for lev in range(d):
        m = 2 ** (d - lev - 1)
        nn = n[off:off + m]; tt = tau[off:off + m]; off += m
        n_lv.append(np.concatenate([nn, nn + noise * rng.normal(size=nn.shape)]))
        t_lv.append(np.concatenate([tt, tt + noise * rng.normal(size=tt.shape)]))
    n_lv.append(rng.normal(size=(1, 3))); t_lv.append(rng.normal(size=1))
    return np.concatenate([q2.ravel(), np.concatenate(n_lv).ravel(), np.concatenate(t_lv), nr + noise * rng.normal(size=3)])

def job(args):
    d, x0, seed = args
    T = Tree(C, d)
    x, f = lbfgs(fg_factory(T), x0, maxit=8000)
    return f / 2, x

if __name__ == "__main__":
    best = pickle.load(open(f'{RUN_DIR}/cubicF_d5.pkl', 'rb'))
    x = best[4]; d = 5
    print("start depth 5:", best[2], flush=True)
    for d in (6, 7):
        rng = np.random.default_rng(d)
        jobs = [(d, grow(x, d - 1, rng, noise), s) for s, noise in enumerate([0.01, 0.03, 0.1, 0.3] * 6)]
        with Pool(24) as p:
            res = p.map(job, jobs, chunksize=1)
        res.sort(key=lambda r: r[0])
        print(f"depth {d} ({2**d} leaves)+F: best {res[0][0]:.9f}  top4 {[round(r[0], 9) for r in res[:4]]}", flush=True)
        x = res[0][1]
        pickle.dump((d, res[0][0], x), open(f'{RUN_DIR}/cubicF_deep_d{d}.pkl', 'wb'))
