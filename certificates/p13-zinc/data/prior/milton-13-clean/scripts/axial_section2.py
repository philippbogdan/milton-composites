import numpy as np, sys
from multiprocessing import Pool
from elas import hill
from joint import Joint
def blk(A3, d3):
    M = np.zeros((6, 6)); M[:3, :3] = A3; M[3:, 3:] = np.diag(d3); return M
F0 = blk([[1, 1, 1], [1, 1, 1], [1, 1, -8]], [3, 3, 0])
S = np.eye(6) + F0 / 20
C = np.linalg.inv(S)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(args):
    a, b = args
    v, y, eq = _J.value(a, b, tmax=1e12, mu=10.0)
    return a, b, v
if __name__ == "__main__":
    aV, aR, bV, bR = hill(C)
    astar = 3 * 40 / (3 * (13 + 3 * np.sqrt(77)))
    ds = [-1e-3, -7e-4, -5e-4, -3e-4, -2e-4, -1e-4, -3e-5, 0, 3e-5, 1e-4, 2e-4, 3e-4, 5e-4, 7e-4, 1e-3]
    jobs = [(astar + d, bR) for d in ds]
    with Pool(15, initializer=init) as p:
        res = p.map(job, jobs, chunksize=1)
    for d, r in zip(ds, res):
        print(f"da={d:+.1e}  v = {r[2]:+.4e}   v/da^2 = {r[2]/max(d*d,1e-30):+.3e}")
