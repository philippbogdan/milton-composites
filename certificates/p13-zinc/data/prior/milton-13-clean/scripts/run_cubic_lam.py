import numpy as np, sys, time
from multiprocessing import Pool
from elas import cubic
from lamtree import optimise
C = cubic(1, 1, 0.5)
def job(args):
    depth, seed = args
    t0 = time.time()
    x, f, T = optimise(C, depth, 0.0, 1.0, 1, 1, seed, maxit=4000)
    return depth, seed, f / 2, time.time() - t0
if __name__ == "__main__":
    depths = [int(a) for a in sys.argv[1].split(',')]
    nseed = int(sys.argv[2])
    jobs = [(d, s) for d in depths for s in range(nseed)]
    with Pool(28) as p:
        res = p.map(job, jobs, chunksize=1)
    for d in depths:
        vals = sorted([r[2] for r in res if r[0] == d])
        tm = np.mean([r[3] for r in res if r[0] == d])
        print(f"depth {d} ({2**d} leaves): best {vals[0]:.8f}  median {np.median(vals):.8f}  top5 {np.round(vals[:5],8)}  avg time {tm:.0f}s")
