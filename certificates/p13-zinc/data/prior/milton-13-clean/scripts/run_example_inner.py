from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, pickle, time, sys
from elas import hill
from inner import cloud, inner_interval
from support import outer_interval
z = np.array([1, 1, 1, 0, 0, 0.]); h = np.array([1, -1, 0, 0, 0, 0.])
C = np.eye(6) + (np.outer(z, h) + np.outer(h, z)) / 3
if __name__ == "__main__":
    depths = tuple(int(x) for x in sys.argv[1].split(','))
    seeds = int(sys.argv[2])
    rs = np.concatenate([[0.0], np.geomspace(1e-2, 1e3, 21)])
    t0 = time.time()
    recs = cloud(C, rs, depths=depths, roots=('P', 'F'), seeds=seeds)
    print("cloud: %d records in %.0fs" % (len(recs), time.time() - t0), flush=True)
    pickle.dump(recs, open(f'{RUN_DIR}/example_cloud_%s.pkl' % sys.argv[1].replace(',', '_'), 'wb'))
    HT = np.load(f'{RUN_DIR}/HT_example.npy', allow_pickle=True).item()
    aV, aR, bV, bR = hill(C)
    for frac in [0.0, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95, 1.0]:
        a = aR + frac * (aV - aR)
        lo, hi = outer_interval(HT, a)
        ilo, ihi = inner_interval(recs, a)
        print(f"frac={frac:.2f} k={a/3:.6f}: outer m in [{lo/2:.6f}, {hi/2:.6f}]   inner m in [{ilo/2:.6f}, {ihi/2:.6f}]   gaps {ilo/2-lo/2:.2e} {hi/2-ihi/2:.2e}")
