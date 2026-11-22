"""Is the steep rise of the inner lower shear boundary of zinc near kappa_V an artefact of shallow trees?
Focused search: minimise  r e:A^-1 e + Tr(D A)  (large r pushes the bulk to the Voigt value) with deeper
trees, and report the best shear found in bulk windows near kappa_V (fractions x of the Hill interval)."""
from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, pickle
from multiprocessing import Pool
from elas import hill, e_h, D6
from crystals import zinc
from lamtree import optimise
from froot import optimise_F
C0 = zinc(); sc = np.linalg.eigvalsh(C0).max(); C = C0 / sc
aV, aR, bV, bR = hill(C)
def job(args):
    r, depth, root, seed = args
    try:
        if root == 'F':
            x, f, T, (xJ, xD) = optimise_F(C, depth, r, 5.0, -1, 1, seed, maxit=4000)
            return r, depth, root, xJ, xD
        x, f, T = optimise(C, depth, r, 5.0, -1, 1, seed, maxit=4000)
        A, _ = T.forward(x)
        return r, depth, root, 1 / (e_h @ np.linalg.inv(A) @ e_h), np.sum(D6 * A) / 5
    except Exception:
        return r, depth, root, np.nan, np.nan
if __name__ == "__main__":
    rs = np.geomspace(3, 3e4, 13)
    jobs = [(r, d, root, s) for r in rs for d in (3, 4, 5) for root in 'PF' for s in range(4)]
    with Pool(26) as p:
        res = [q for q in p.map(job, jobs, chunksize=1) if np.isfinite(q[3])]
    pickle.dump(res, open(f'{RUN_DIR}/zinc_voigt_side.pkl', 'wb'))
    xs = np.array([(q[3] - aR) / (aV - aR) for q in res]); ms = np.array([q[4] / 2 * sc for q in res]); ds = np.array([q[1] for q in res])
    print("bulk fraction window : best (lowest) shear found [GPa] by depth 3 / 4 / 5")
    for lo, hi in ((0.85, 0.90), (0.90, 0.94), (0.94, 0.97), (0.97, 0.99), (0.99, 0.999), (0.999, 1.0000001)):
        row = []
        for d in (3, 4, 5):
            sel = (xs >= lo) & (xs <= hi) & (ds == d)
            row.append(f"{ms[sel].min():8.4f} (n={sel.sum():3d})" if sel.any() else "    -          ")
        print(f"  x in [{lo:.3f},{hi:.3f}] : " + "   ".join(row))
