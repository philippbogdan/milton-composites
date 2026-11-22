import sys, numpy as np, time, pickle
from multiprocessing import Pool
from so2tree import optimise
from so2 import ghat
def job(args):
    r, d, s = args
    try:
        W, x, mean2 = optimise(d, r, s, maxit=3000)
        return r, d, s, W, mean2, x
    except Exception as ex:
        return r, d, s, -1.0, 0.0, None
if __name__ == "__main__":
    rs = [float(v) for v in sys.argv[1].split(',')]
    depths = [int(v) for v in sys.argv[2].split(',')]
    seeds = int(sys.argv[3])
    jobs = [(r, d, s) for r in rs for d in depths for s in range(seeds)]
    t0 = time.time()
    with Pool(28) as p:
        res = p.map(job, jobs, chunksize=1)
    pickle.dump(res, open('/tmp/so2_res_%s.pkl' % sys.argv[4], 'wb'))
    print("time %.0fs" % (time.time() - t0))
    print("    r     bound max_j  G_M      " + "  ".join(f"d={d:<2d}(mean^2)" for d in depths))
    for r in rs:
        GM = max(4 / 7 + 3 * r / 7, 1 / 2 + 3 * r / 4)
        row = []
        for d in depths:
            rr = [q for q in res if q[0] == r and q[1] == d]
            b = max(rr, key=lambda q: q[3])
            row.append(f"{b[3]:.6f}({b[4]:.3f})")
        print(f"{r:7.4f}  {ghat(r).max():.6f}  {GM:.6f}  " + "  ".join(row))
