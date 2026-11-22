"""Deeper second-order trees, warm-started level by level (two perturbed copies of the best tree)."""
import sys, numpy as np, pickle, time
from multiprocessing import Pool
from so2tree import SOTree, optimise
from so2 import ghat

def grow(x, d, rng, noise):
    T = SOTree(d, 0.3); q, n, tau = T.unpack(x)
    q2 = np.concatenate([q, q + noise * rng.normal(size=q.shape)])
    n_lv = []; t_lv = []; off = 0
    for lev in range(d):
        m = 2 ** (d - lev - 1)
        nn = n[off:off + m]; tt = tau[off:off + m]; off += m
        n_lv.append(np.concatenate([nn, nn + noise * rng.normal(size=nn.shape)]))
        t_lv.append(np.concatenate([tt, tt + noise * rng.normal(size=tt.shape)]))
    n_lv.append(rng.normal(size=(1, 3))); t_lv.append(rng.normal(size=1))
    return np.concatenate([q2.ravel(), np.concatenate(n_lv).ravel(), np.concatenate(t_lv)])

def job(args):
    r, d, x0, seed = args
    try:
        W, x, mean2 = optimise(d, r, seed, maxit=6000, x0=x0)
        return W, x, mean2
    except Exception:
        return -1.0, None, 0.0

if __name__ == "__main__":
    r = float(sys.argv[1]); dmax = int(sys.argv[2])
    res = pickle.load(open('/tmp/so2_res_a.pkl', 'rb'))
    cand = [q for q in res if abs(q[0] - r) < 1e-9 and q[1] == 5]
    best = max(cand, key=lambda q: q[3]); x = best[5]; d = 5
    print(f"r={r}: bound {ghat(r).max():.6f}; depth 5: {best[3]:.6f}", flush=True)
    for d in range(6, dmax + 1):
        rng = np.random.default_rng(d)
        jobs = [(r, d, grow(x, d - 1, rng, noise), s) for s, noise in enumerate([0.02, 0.05, 0.1, 0.2, 0.4, 0.8] * 2)]
        t0 = time.time()
        with Pool(12) as p:
            out = p.map(job, jobs, chunksize=1)
        W, x, mean2 = max(out, key=lambda t: t[0])
        print(f"   depth {d} ({2**d} leaves): {W:.6f}  mean^2 {mean2:.4f}  ({time.time()-t0:.0f}s)   top3 {sorted([round(o[0],6) for o in out])[-3:]}", flush=True)
        pickle.dump((r, d, W, x), open(f'/tmp/so2_deep_r{r}_d{d}.pkl', 'wb'))
