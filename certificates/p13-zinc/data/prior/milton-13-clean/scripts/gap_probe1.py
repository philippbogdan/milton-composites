import numpy as np
from multiprocessing import Pool
from elas import hill
from joint import Joint
def blk(A3, d3):
    M = np.zeros((6, 6)); M[:3, :3] = A3; M[3:, 3:] = np.diag(d3); return M
F = blk([[17, 2, -5], [2, -12, -4], [-5, -4, 9]], [-8, -10, 4]) / 14.0
S = np.eye(6) + F / 4
C = np.linalg.inv(S)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(ab):
    v, y, eq = _J.value(ab[0], ab[1], tmax=1e11, mu=10.0)
    return v
if __name__ == "__main__":
    aV, aR, bV, bR = hill(C)
    print("eig S:", np.round(np.linalg.eigvalsh(S), 4))
    print("Hill bulks: %.10f %.10f (23080/66321 = %.10f);  b in [%.9f, %.9f]" % (aR / 3, aV / 3, 23080 / 66321, bR, bV))
    pts = [(1.0, 1.0), (1.0, 1.0 + 1e-6), (1.0, 1.0 - 1e-6), (1.0 + 1e-4, 1.0), (1.0 + 1e-3, 1.0), (1.0 + 5e-3, 1.0), (1.0, 1.001), (1.0, 1.01), (1.0, 1.0167), (1.0, 1.02)]
    with Pool(len(pts), initializer=init) as p:
        vs = p.map(job, pts)
    for (a, b), v in zip(pts, vs):
        print(f"(k,mu)=({a/3:.7f},{b/2:.7f}):  v = {v:+.3e}  ->", "NOT excluded" if v < 1e-9 else "excluded")
