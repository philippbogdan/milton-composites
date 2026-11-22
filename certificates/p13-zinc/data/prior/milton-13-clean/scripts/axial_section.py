import numpy as np, sys
from multiprocessing import Pool
from elas import hill
from joint import Joint
def blk(A3, d3):
    M = np.zeros((6, 6)); M[:3, :3] = A3; M[3:, 3:] = np.diag(d3); return M
F0 = blk([[1, 1, 1], [1, 1, 1], [1, 1, -8]], [3, 3, 0])
Fm = blk([[25, 13, -17], [13, 25, -17], [-17, -17, -8]], [-27, -27, 12]) / 7.0
which = sys.argv[1]
S = np.eye(6) + (F0 if which == '0' else Fm) / 20
C = np.linalg.inv(S)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(args):
    a, b = args
    v, y, eq = _J.value(a, b, tmax=1e11, mu=10.0)
    return a, b, v
if __name__ == "__main__":
    aV, aR, bV, bR = hill(C)
    astar = 3 * 40 / (3 * (13 + 3 * np.sqrt(77)))
    print("aR, aV =", aR, aV, " b_R =", bR, " a* (S0 formula) =", astar)
    As = sorted(list(np.linspace(aR, aV, 21)) + [astar, astar - 1e-3, astar + 1e-3, astar - 1e-4, astar + 1e-4])
    jobs = [(a, bR) for a in As] + [(a, bR * (1 + 1e-6)) for a in As]
    with Pool(30, initializer=init) as p:
        res = p.map(job, jobs, chunksize=1)
    n = len(As)
    for i, a in enumerate(As):
        print(f"a={a:.6f} (k={a/3:.6f})  v(b=b_R) = {res[i][2]:+.3e}   v(b=b_R(1+1e-6)) = {res[n+i][2]:+.3e}")
