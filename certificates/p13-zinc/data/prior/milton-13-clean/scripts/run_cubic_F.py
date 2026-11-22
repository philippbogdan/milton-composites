from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, time, pickle
from multiprocessing import Pool
from elas import cubic
from froot import optimise_F
C = cubic(1, 1, 0.5)
def job(args):
    depth, seed = args
    t0 = time.time()
    x, f, T, xs = optimise_F(C, depth, 0.0, 1.0, 1, 1, seed, maxit=6000)
    return depth, seed, f / 2, time.time() - t0, x
if __name__ == "__main__":
    depths = [int(a) for a in sys.argv[1].split(',')]
    nseed = int(sys.argv[2])
    jobs = [(d, s) for d in depths for s in range(nseed)]
    with Pool(30) as p:
        res = p.map(job, jobs, chunksize=1)
    for d in depths:
        rr = sorted([r for r in res if r[0] == d], key=lambda r: r[2])
        vals = [r[2] for r in rr]
        tm = np.mean([r[3] for r in rr])
        print(f"depth {d} ({2**d} leaves)+F: best {vals[0]:.9f}  median {np.median(vals):.9f}  top4 {np.round(vals[:4],9)}  avg time {tm:.0f}s")
        pickle.dump(rr[0], open(f'{RUN_DIR}/cubicF_d{d}.pkl', 'wb'))
