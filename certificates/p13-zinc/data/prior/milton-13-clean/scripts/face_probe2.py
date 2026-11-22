"""Consistency probe of CYCLIC_HILL.md (245): C = (1/11)[[13,-6,2],[-6,5,4],[2,4,15]] (+) I_3;
claimed Hill bulks 37/1023 and 1/3 and exact maximum shear 1/2 for kappa in
[0.23090341034, 0.23101596350].  The joint test must not exclude (kappa, 1/2) there."""
import numpy as np
from multiprocessing import Pool
from elas import hill
from joint import Joint
C = np.zeros((6, 6)); C[:3, :3] = np.array([[13, -6, 2], [-6, 5, 4], [2, 4, 15.]]) / 11; C[3:, 3:] = np.eye(3)
aV, aR, bV, bR = hill(C)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(k):
    return _J.value(3 * k, bV, tmax=1e11, mu=10.0)[0]
if __name__ == "__main__":
    print("eig C:", np.round(np.linalg.eigvalsh(C), 4), " Hill bulks %.8f %.8f (claimed 37/1023=%.8f, 1/3); mu_V = %.6f" % (aR / 3, aV / 3, 37 / 1023, bV / 2))
    ks = [0.20, 0.225, 0.2290, 0.2300, 0.23090341034, 0.23096, 0.23101596350, 0.2320, 0.2330, 0.2360, 0.26]
    with Pool(len(ks), initializer=init) as p:
        vs = p.map(job, ks)
    for k, v in zip(ks, vs):
        print(f"kappa={k:.11f} at mu=1/2: v = {v:+.3e} -> {'not excluded' if v < 1e-9 else 'excluded'}")
