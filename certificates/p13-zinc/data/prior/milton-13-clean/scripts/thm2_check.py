"""Numerical check of Theorem 2 (joint test == four energy families) at high resolution."""
import numpy as np, sys
from multiprocessing import Pool
from elas import hill
from crystals import CRYSTALS
from translation import energy_test
from joint import Joint
name = sys.argv[1]; frac = float(sys.argv[2])
C0 = CRYSTALS[name](); C = C0 / np.linalg.eigvalsh(C0).max()
aV, aR, bV, bR = hill(C)
a = aR + frac * (aV - aR)
def edge_job(args):
    eps, eta, th = args
    r = np.tan(th) ** 2
    val, Q = energy_test(C, eps, eta, np.sqrt(r), 1.0, tmax=1e11)
    return val - r * a ** eps
_J = None
def jinit():
    global _J
    _J = Joint(C)
def jjob(b):
    v, y, eq = _J.value(a, b, tmax=1e11, mu=10.0)
    return v
if __name__ == "__main__":
    with Pool(30) as p:
        edges = {}
        for eta in (1, -1):
            best = -np.inf
            for eps in (1, -1):
                lo, hi = 0.0, np.pi / 2 - 1e-4
                for it in range(5):                      # nested grid refinement (concave in r)
                    ths = np.linspace(lo, hi, 30)
                    vals = p.map(edge_job, [(eps, eta, th) for th in ths])
                    i = int(np.argmax(vals)); lo = ths[max(i - 1, 0)]; hi = ths[min(i + 1, 29)]
                best = max(best, max(vals))
            edges[eta] = best / 5
    blo, bhi = edges[1], 1 / edges[-1]
    print(f"{name} frac={frac}: a={a:.8f}; four-family interval b in [{blo:.9f}, {bhi:.9f}]", flush=True)
    with Pool(30, initializer=jinit) as p:
        offs = np.array([-3e-5, -1e-5, -3e-6, -1e-6, 1e-6, 3e-6, 1e-5, 3e-5])
        vlo = p.map(jjob, list(blo * (1 + offs)))
        vhi = p.map(jjob, list(bhi * (1 + offs)))
    print("  relative offsets:", offs)
    print("  joint v near lower edge:", " ".join(f"{v:+.1e}" for v in vlo))
    print("  joint v near upper edge:", " ".join(f"{v:+.1e}" for v in vhi))
