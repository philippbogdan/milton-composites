from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, time
from multiprocessing import Pool
from elas import hill
from support import support_grid, outer_interval, default_rs
from joint import Joint
z = np.array([1, 1, 1, 0, 0, 0.]); h = np.array([1, -1, 0, 0, 0, 0.])
C = np.eye(6) + (np.outer(z, h) + np.outer(h, z)) / 3
_J = None
def jinit():
    global _J
    _J = Joint(C)
def jjob(args):
    a, b = args
    v, y, eq = _J.value(a, b, tmax=1e9)
    return a, b, v
if __name__ == "__main__":
    aV, aR, bV, bR = hill(C)
    print("Hill: k in [%.6f, %.6f], m in [%.6f, %.6f]" % (aR / 3, aV / 3, bR / 2, bV / 2), flush=True)
    t0 = time.time()
    HT = support_grid(C, default_rs(61, 1e4), tmax=1e9)
    print("support grid done in %.0fs" % (time.time() - t0), flush=True)
    np.save(f'{RUN_DIR}/HT_example.npy', HT, allow_pickle=True)
    jobs = []; info = []
    for frac in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
        a = aR + frac * (aV - aR)
        lo, hi = outer_interval(HT, a)
        info.append((frac, a, lo, hi))
        for b in [lo - 2e-3, lo + 2e-4, lo + 1e-3, lo + 4e-3, 0.5 * (lo + hi), hi - 4e-3, hi - 1e-3, hi - 2e-4, hi + 2e-3]:
            jobs.append((a, b))
    with Pool(30, initializer=jinit) as p:
        res = p.map(jjob, jobs, chunksize=1)
    for frac, a, lo, hi in info:
        print(f"frac={frac:.2f} k={a/3:.6f}: energy tests m in [{lo/2:.6f}, {hi/2:.6f}]")
        print("    joint v at m-offsets (lo-1e-3, lo+1e-4, lo+5e-4, lo+2e-3, mid, hi-2e-3, hi-5e-4, hi-1e-4, hi+1e-3):")
        print("    ", " ".join(f"{v:+.1e}" for (aa, bb, v) in res if aa == a))
