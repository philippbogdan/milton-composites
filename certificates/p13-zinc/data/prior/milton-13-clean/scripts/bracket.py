"""Two-sided bracket of the isotropic bulk-shear region of a crystal:
outer = complete second-moment region (four translation support functions on a weight grid),
inner = laminate trees (plain and self-consistent roots) through the support-function hull."""
from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, time, pickle, json
from elas import hill
from crystals import CRYSTALS
from support import support_grid, outer_interval, default_rs
from inner import cloud, inner_interval

if __name__ == "__main__":
    name = sys.argv[1]
    depths = tuple(int(x) for x in sys.argv[2].split(','))
    seeds = int(sys.argv[3])
    C0 = CRYSTALS[name]()
    scale = np.linalg.eigvalsh(C0).max()
    C = C0 / scale
    aV, aR, bV, bR = hill(C)
    print(f"{name}: scale {scale:.4f}; Hill k in [{aR/3*scale:.4f}, {aV/3*scale:.4f}], m in [{bR/2*scale:.4f}, {bV/2*scale:.4f}]", flush=True)
    t0 = time.time()
    rs = default_rs(49, 1e4)
    HT = support_grid(C, rs, tmax=1e9)
    print("outer grid %.0fs" % (time.time() - t0), flush=True)
    t0 = time.time()
    rs2 = np.concatenate([[0.0], np.geomspace(1e-2, 1e3, 21)])
    recs = cloud(C, rs2, depths=depths, roots=('P', 'F'), seeds=seeds)
    print("inner cloud %d records %.0fs" % (len(recs), time.time() - t0), flush=True)
    pickle.dump(dict(C=C, scale=scale, HT=HT, recs=recs), open(f'{RUN_DIR}/bracket_{name}.pkl', 'wb'))
    rows = []
    fr = [0.5] if abs(aV - aR) < 1e-12 else [0.02, 0.1, 0.25, 0.5, 0.75, 0.9, 0.98]
    for frac in fr:
        a = aR + frac * (aV - aR)
        lo, hi = outer_interval(HT, a)
        ilo, ihi = inner_interval(recs, a)
        rows.append((frac, a / 3 * scale, lo / 2 * scale, hi / 2 * scale, ilo / 2 * scale, ihi / 2 * scale))
        print(f"  x={frac:.2f} k={a/3*scale:9.4f}: outer m in [{lo/2*scale:9.4f}, {hi/2*scale:9.4f}]  inner m in [{ilo/2*scale:9.4f}, {ihi/2*scale:9.4f}]  "
              f"rel gaps lo {(ilo-lo)/lo:.2e} hi {(hi-ihi)/hi:.2e}", flush=True)
    json.dump(rows, open(f'{RUN_DIR}/bracket_{name}.json', 'w'))
