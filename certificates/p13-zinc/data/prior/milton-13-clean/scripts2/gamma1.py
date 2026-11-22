"""gamma_1(r) = max over rotations R and normals n of q(n; K - K_R)/|K - K_R|^2:
the value reached by Astra's self-similar construction (39) of WEAK_CUBIC.md with the best single rotation."""
import sys
sys.path.insert(0, '../scripts')
import numpy as np
from multiprocessing import Pool
from so2 import K0, Krot, q, ghat, Gamma
from lamtree import lbfgs

def ratio(x, r):
    qt = x[:4]; n = x[4:7] / np.linalg.norm(x[4:7])
    D = K0 - Krot(qt)
    nn = np.sum(D * D)
    if nn < 1e-14:
        return 0.0
    return q(n, D, r) / nn

def best(args):
    r, seed = args
    rng = np.random.default_rng(seed)
    x0 = rng.normal(size=7)
    def fg(x):
        f0 = -ratio(x, r)
        g = np.zeros(7); h = 1e-6
        for k in range(7):
            xp = x.copy(); xp[k] += h; xm = x.copy(); xm[k] -= h
            g[k] = (-ratio(xp, r) + ratio(xm, r)) / (2 * h)
        return f0, g
    x, f = lbfgs(fg, x0, maxit=300)
    return r, -f, x

if __name__ == "__main__":
    rs = [0.05, 0.10, 1 / 6, 0.20, 0.25, 0.2917, 0.35, 0.40, 0.45, 0.499]
    with Pool(24) as p:
        res = p.map(best, [(r, s) for r in rs for s in range(24)])
    print("   r      G_M(Astra)   gamma_1     max_j ghat_j   (argmax j)   fraction of bound reached")
    for r in rs:
        vals = [(v, x) for (rr, v, x) in res if rr == r]
        v, x = max(vals, key=lambda t: t[0])
        GM = max(4 / 7 + 3 * r / 7, 1 / 2 + 3 * r / 4)
        g = ghat(r)
        qt = x[:4] / np.linalg.norm(x[:4]); ang = 2 * np.degrees(np.arccos(min(1, abs(qt[0]))))
        print(f"{r:7.4f}  {GM:10.6f}  {v:10.6f}  {g.max():10.6f}      {g.argmax()}        {v/g.max():.5f}    rot angle {ang:6.2f} deg, axis {np.round(qt[1:]/max(np.linalg.norm(qt[1:]),1e-12),3)}, n {np.round(x[4:7]/np.linalg.norm(x[4:7]),3)}")
