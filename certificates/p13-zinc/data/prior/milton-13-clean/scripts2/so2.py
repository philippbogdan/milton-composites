"""Second-order (weak-anisotropy) problem for cubic crystals C = a J + p D + h K, K = P_d - 2D/5.

b_min = p - (h^2 |K|^2/5) * gfrak + O(h^3),  |K|^2 = 6/5.   With x = p = 1 and r = 1/(a+2):
   gamma(r) := gfrak  lies between the laminate value and  max_j ghat_j(r),
   ghat_j = m_j + 3 v_j r,  m = (16/35, 1/2, 4/7, 1/2, 0),  v = (12/35, 2/7, 1/7, 0, 0).
Energy of a jump Delta (harmonic quartic, 6x6 Kelvin matrix) across layers normal to n:
   q(n; Delta) = Tr(Delta Gamma_B(n) Delta),  Gamma_B(n) = U (U^T B U)^-1 U^T,  B = a J + D.
"""
import sys
sys.path.insert(0, '../scripts')
import numpy as np
from elas import J6, D6, rot6, quat_rot, wave_basis, KB, to_vec

Pd = np.zeros((6, 6)); Pd[:3, :3] = np.eye(3) - np.ones((3, 3)) / 3
K0 = Pd - 2 * D6 / 5
M_J = np.array([16 / 35, 1 / 2, 4 / 7, 1 / 2, 0.0]); V_J = np.array([12 / 35, 2 / 7, 1 / 7, 0.0, 0.0])

def ghat(r):
    return M_J + 3 * V_J * r

def Gamma(n, r):
    """Gamma_B(n) for B = a J + D with a = 1/r - 2."""
    a = 1.0 / r - 2.0
    B = a * J6 + D6
    U, _ = wave_basis(n)
    return U @ np.linalg.inv(U.T @ B @ U) @ U.T

def q(n, Delta, r):
    return np.sum((Delta @ Gamma(n, r)) * Delta)

def Krot(qt):
    R = rot6(quat_rot(np.asarray(qt, float) / np.linalg.norm(qt)))
    return R @ K0 @ R.T

if __name__ == "__main__":
    print("|K|^2 =", np.sum(K0 * K0), " trace", np.trace(K0), " K e:", np.abs(K0 @ np.array([1, 1, 1, 0, 0, 0.])).max())
    # check the angular-order weights: harmonic quartic of pure order j about z
    import itertools
    def harm(poly):       # poly: dict {(i,j,l): coef} for x^i y^j z^l (degree 4) -> symmetric 4-tensor -> Kelvin 6x6
        T = np.zeros((3, 3, 3, 3))
        from math import factorial
        for (i, j, l), c in poly.items():
            idx = [0] * i + [1] * j + [2] * l
            perms = set(itertools.permutations(idx))
            for pm in perms:
                T[pm] += c / len(perms)
        return np.einsum('Iij,ijkl,Jkl->IJ', KB, T, KB)
    r = 0.29
    n = np.array([0, 0, 1.0])
    tests = {0: {(0, 0, 4): 1, (2, 0, 2): -3, (0, 2, 2): -3, (4, 0, 0): 3 / 8, (2, 2, 0): 6 / 8, (0, 4, 0): 3 / 8},
             1: {(1, 0, 3): 1, (3, 0, 1): -3 / 4, (1, 2, 1): -3 / 4},
             2: {(2, 0, 2): 1, (0, 2, 2): -1, (4, 0, 0): -1 / 6, (0, 4, 0): 1 / 6},
             3: {(3, 0, 1): 1, (1, 2, 1): -3},
             4: {(4, 0, 0): 1, (2, 2, 0): -6, (0, 4, 0): 1}}
    for j, poly in tests.items():
        H = harm(poly)
        print(j, "trace-free:", np.abs(np.einsum('iikl->kl', np.einsum('Iij,IJ,Jkl->ijkl', KB, H, KB))).max() < 1e-12,
              " ratio q/|H|^2 =", q(n, H, r) / np.sum(H * H), " ghat_j =", ghat(r)[j])
