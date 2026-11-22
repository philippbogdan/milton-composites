import numpy as np, sys
from elas import hill, J6, D6, e_h
from translation import energy_test
def blk(A3, d3):
    M = np.zeros((6, 6)); M[:3, :3] = A3; M[3:, 3:] = np.diag(d3); return M
F0 = blk([[1, 1, 1], [1, 1, 1], [1, 1, -8]], [3, 3, 0])
Fm = blk([[25, 13, -17], [13, 25, -17], [-17, -17, -8]], [-27, -27, 12]) / 7.0
for name, F in (("S0 = I + F0/20", F0), ("S- = I + F-/20", Fm)):
    S = np.eye(6) + F / 20
    C = np.linalg.inv(S)
    aV, aR, bV, bR = hill(C)
    print(name, " eig(S) min %.4f" % np.linalg.eigvalsh(S).min(), " Hill k in [%.6f, %.6f], m in [%.6f, %.6f]" % (aR / 3, aV / 3, bR / 2, bV / 2))
    for tmax in (1e9, 1e12):
        val, Q = energy_test(C, +1, +1, 0.0, 1.0, tmax=tmax)
        print("   strain-energy bound: m >= %.12f   (m - mu_R = %.3e)" % (val / 10, val / 10 - bR / 2))
        val2, Q2 = energy_test(C, +1, -1, 0.0, 1.0, tmax=tmax)
        print("   stress-energy bound: m <= %.12f   (mu_V - m = %.3e)" % (5 / (2 * val2), bV / 2 - 5 / (2 * val2)))
