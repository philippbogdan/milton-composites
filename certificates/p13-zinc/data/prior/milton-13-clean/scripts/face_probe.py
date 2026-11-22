"""Consistency probe of SHEAR_FACES.md (63): crystal C = N (+) I_3; claimed exact maximum shear 1/2
(the Voigt value) on kappa in [0.2548207459, 0.2603217372], and maximum-shear bulks confined to
[23/96, 11/42].  The joint second-moment test must NOT exclude (kappa, 1/2) inside the first interval."""
import numpy as np
from multiprocessing import Pool
from elas import hill
from joint import Joint
C = np.zeros((6, 6)); C[:3, :3] = [[1, -0.5, 0], [-0.5, 0.5, 0.5], [0, 0.5, 1.5]]; C[3:, 3:] = np.eye(3)
_J = None
def init():
    global _J
    _J = Joint(C)
def job(k):
    return _J.value(3 * k, bV, tmax=1e11, mu=10.0)[0]
aV, aR, bV, bR = hill(C)
if __name__ == "__main__":
    print("eig C:", np.round(np.linalg.eigvalsh(C), 4), " Hill bulks %.6f %.6f (claimed 1/18, 1/3); mu_V = %.6f" % (aR / 3, aV / 3, bV / 2))
    ks = [0.20, 0.235, 23 / 96, 0.25, 0.2548207459, 0.2575, 0.2603217372, 11 / 42, 0.265, 0.28, 0.31]
    with Pool(len(ks), initializer=init) as p:
        vs = p.map(job, ks)
    for k, v in zip(ks, vs):
        print(f"kappa={k:.10f} at mu=1/2: v = {v:+.3e} -> {'not excluded' if v < 1e-9 else 'excluded'}")
