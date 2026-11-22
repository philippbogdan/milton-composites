"""Probe of AXIAL_SHEAR.md: two transversely isotropic crystals with claimed exact extrema
(min mu = 9/28, max mu = 5/7 at kappa = 1/3).  If the claims hold, the complete second-moment bound
must equal these values, and laminates must approach them."""
import numpy as np
from elas import e_h, to_vec, hill, D6
from translation import energy_test
from froot import froot
n = np.array([0, 0, 1.0])
v = to_vec((3 * np.outer(n, n) - np.eye(3)) / np.sqrt(6))
P1 = np.zeros((6, 6)); P1[3, 3] = P1[4, 4] = 1                      # 23, 13
d = np.array([1, -1, 0, 0, 0, 0]) / np.sqrt(2)
P2 = np.outer(d, d); P2[5, 5] = 1                                    # (11-22)/sqrt2, 12
def ti(a, x, y, z):
    return a * np.outer(e_h, e_h) + x * np.outer(v, v) + y * P1 + z * P2
C1 = ti(1, 1, 0.5, 29 / 42)
aV, aR, bV, bR = hill(C1)
val, Q = energy_test(C1, +1, +1, 0.0, 1.0, tmax=1e12)
print("row 1: Hill shear [%.6f, %.6f] (claimed 145/458=%.6f, 71/210=%.6f)" % (bR / 2, bV / 2, 145 / 458, 71 / 210))
print("       second-moment lower bound m >= %.10f ; claimed minimum 9/28 = %.10f ; (F) at axial normal: %.10f" % (val / 10, 9 / 28, froot(C1, n)[1][0] / 2))
S2 = ti(1, 1, 169 / 200, 0.5); C2 = np.linalg.inv(S2)
aV, aR, bV, bR = hill(C2)
val2, Q2 = energy_test(C2, +1, -1, 0.0, 1.0, tmax=1e12)
print("row 2: Hill shear [%.6f, %.6f] (claimed 250/369=%.6f, 249/338=%.6f)" % (bR / 2, bV / 2, 250 / 369, 249 / 338))
print("       second-moment upper bound m <= %.10f ; claimed maximum 5/7 = %.10f" % (5 / (2 * val2), 5 / 7))
