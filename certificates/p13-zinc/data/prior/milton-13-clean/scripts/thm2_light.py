"""Fine-resolution check of Theorem 2 on the example crystal at the mid bulk: the four-family
interval (computed by nested refinement in the weight) against the joint test (18)."""
import numpy as np
from multiprocessing import Pool
from elas import hill
from crystals import example
from joint import Joint
C0 = example(); sc = np.linalg.eigvalsh(C0).max(); C = C0 / sc
aV, aR, bV, bR = hill(C); a = 0.5 * (aR + aV)
blo, bhi = 0.484230231, 0.534616152          # from thm2_check.py (scaled units)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(b):
    return _J.value(a, b, tmax=1e10, mu=10.0)[0]
if __name__ == "__main__":
    offs = [-1e-5, -2e-6, 2e-6, 1e-5]
    with Pool(8, initializer=init) as p:
        v = p.map(job, [blo * (1 + o) for o in offs] + [bhi * (1 + o) for o in offs])
    print("a =", a, " unscaled k =", a * sc / 3)
    print("lower edge  m =", blo * sc / 2, ": joint v at relative offsets", offs, "->", " ".join(f"{x:+.1e}" for x in v[:4]))
    print("upper edge  m =", bhi * sc / 2, ": joint v at relative offsets", offs, "->", " ".join(f"{x:+.1e}" for x in v[4:]))
