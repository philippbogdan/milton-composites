"""Inner shear intervals at the EXACT Hill bulks of the example crystal: laminate trees whose leaves are
rotated copies of a hydrostatically uniform pre-laminate L+ (L+ e = aV e) or L- (L-^-1 e = e/aR).
Every such laminate keeps the exact Hill bulk, so only the shear observable is optimised."""
from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np, sys, pickle, time
from multiprocessing import Pool
from elas import laminate, rot6, quat_rot, hill, e_h, D6
from crystals import example
from lamtree import optimise, Tree
from froot import optimise_F

C = example()
P12 = rot6(quat_rot(np.array([0, 1, 1, 0.]) / np.sqrt(2)))
Lp = laminate([C, P12 @ C @ P12.T], [0.5, 0.5], [0, 0, 1.])
Lm = laminate([C, P12 @ C @ P12.T], [0.5, 0.5], [1, 1, 0.])
aV, aR, bV, bR = hill(C)
def job(args):
    which, eta, depth, root, seed = args
    L = Lp if which == '+' else Lm
    if root == 'F':
        x, f, T, (xJ, xD) = optimise_F(L, depth, 0.0, 5.0, 1, eta, seed, maxit=4000)
        return which, eta, depth, root, seed, xJ, xD, x
    x, f, T = optimise(L, depth, 0.0, 5.0, 1, eta, seed, maxit=4000)
    A, _ = T.forward(x)
    b = np.sum(D6 * A) / 5 if eta > 0 else 5 / np.sum(D6 * np.linalg.inv(A))
    return which, eta, depth, root, seed, e_h @ A @ e_h, b, x
if __name__ == "__main__":
    print("L+ e residual:", np.abs(Lp @ e_h - aV * e_h).max(), "  L- inverse residual:", np.abs(np.linalg.inv(Lm) @ e_h - e_h / aR).max())
    depths = [int(v) for v in sys.argv[1].split(',')]
    jobs = [(w, eta, d, root, s) for w in '+-' for eta in (1, -1) for d in depths for root in 'PF' for s in range(int(sys.argv[2]))]
    with Pool(30) as p:
        res = p.map(job, jobs, chunksize=1)
    pickle.dump(res, open(f'{RUN_DIR}/endpoint_inner.pkl', 'wb'))
    for w in '+-':
        a0 = aV if w == '+' else aR
        lo = min(r[6] for r in res if r[0] == w and r[1] == 1)
        hi = max(r[6] for r in res if r[0] == w and r[1] == -1)
        chk = max(abs(r[5] - a0) for r in res if r[0] == w)
        print(f"exact bulk k = {a0/3:.6f} ({'Voigt' if w=='+' else 'Reuss'}): attainable m in [{lo/2:.6f}, {hi/2:.6f}]   (bulk deviation {chk:.1e})")
        for d in depths:
            for root in 'PF':
                l = min(r[6] for r in res if r[0] == w and r[1] == 1 and r[2] == d and r[3] == root)
                h = max(r[6] for r in res if r[0] == w and r[1] == -1 and r[2] == d and r[3] == root)
                print(f"     depth {d} root {root}: [{l/2:.6f}, {h/2:.6f}]")
