"""Quadratic (second-moment) outer bounds for isotropic polycrystals.

energy tests (16a):  T invariant on V(x)V,  L_{eps,eta} - T >= 0,  T >= 0 on mixed waves
                     =>  diag(a^eps, 5 b^eta) >= Q(T)
joint test (18):     T invariant on (V(x)V)^2, T<=0 on graph{(X,CX)}, T>=0 on waves U(+)V
                     =>  T(z)<=0,  z=(I, aJ+bD)
"""
import numpy as np
from elas import J6, D6, wave_basis, e_h
from invforms import commutant36
from sdp import LMI, solve

SYM, SKEW = commutant36()
I36 = np.eye(36)
vJ = J6.reshape(36); vD = D6.reshape(36)
n0 = np.array([0.0, 0.0, 1.0])
U0, V0 = wave_basis(n0)

def load_proj(P):
    """Operator X -> X P on vec(X) (row-major)."""
    return np.kron(np.eye(6), P.T)

def field_op(A):
    """Operator X -> A X."""
    return np.kron(A, np.eye(6))

def energy_test(C, eps, eta, u, v, tmax=1e10, verbose=False, return_T=False):
    """Best certified lower bound on  u^2 a^eps + 5 v^2 b^eta  from (16a)."""
    S = np.linalg.inv(C)
    Leps = C if eps > 0 else S
    Leta = C if eta > 0 else S
    Lop = field_op(Leps) @ load_proj(J6) + field_op(Leta) @ load_proj(D6)
    Lop = 0.5 * (Lop + Lop.T)
    # wave space: hydrostatic column in U0 (strain) or V0 (stress); deviatoric columns likewise
    Wh = U0 if eps > 0 else V0
    Wd = U0 if eta > 0 else V0
    # load basis: e_h and 5 deviatoric orthonormal vectors
    w, vec = np.linalg.eigh(D6)
    Dv = vec[:, w > 0.5]                      # 6x5
    cols = []
    for k in range(Wh.shape[1]):
        cols.append(np.outer(Wh[:, k], e_h).reshape(36))
    for k in range(Wd.shape[1]):
        for a in range(5):
            cols.append(np.outer(Wd[:, k], Dv[:, a]).reshape(36))
    Wm = np.array(cols).T                     # 36 x 18
    z = u * vJ + v * vD
    c = np.array([z @ T @ z for T in SYM])
    blocks = [LMI(Lop, -SYM), LMI(np.zeros((18, 18)), np.array([Wm.T @ T @ Wm for T in SYM]))]
    # strictly feasible start: T = eps0 * identity
    lam = np.linalg.eigvalsh(Lop).min()
    Id = np.array([np.trace(T) for T in SYM])  # coefficients of identity in orthonormal basis
    y0 = 0.5 * lam * Id
    y, val, gap = solve(c, blocks, y0, tmax=tmax, verbose=verbose)
    T = np.tensordot(y, SYM, axes=1)
    Q = np.array([[vJ @ T @ vJ, vJ @ T @ vD], [vD @ T @ vJ, vD @ T @ vD]])
    if return_T:
        return val, Q, T
    return val, Q

# ---------- joint (18) ----------
def joint_basis():
    """Basis of invariant symmetric forms on the 72-dim (strain,stress) space."""
    Z = np.zeros((36, 36))
    out = []
    for T in SYM:
        out.append(np.block([[T, Z], [Z, Z]]))
        out.append(np.block([[Z, Z], [Z, T]]))
        out.append(np.block([[Z, T / np.sqrt(2)], [T / np.sqrt(2), Z]]))
    for K in SKEW:
        out.append(np.block([[Z, K / np.sqrt(2)], [-K / np.sqrt(2), Z]]))
    return np.array(out)

JB = joint_basis()

def joint_setup(C):
    G = np.vstack([I36, field_op(C)])                      # 72 x 36
    Wu = np.array([np.outer(U0[:, k], np.eye(6)[a]).reshape(36) for k in range(3) for a in range(6)]).T
    Wv = np.array([np.outer(V0[:, k], np.eye(6)[a]).reshape(36) for k in range(3) for a in range(6)]).T
    W = np.block([[Wu, np.zeros((36, 18))], [np.zeros((36, 18)), Wv]])   # 72 x 36
    FG = -np.array([G.T @ T @ G for T in JB])
    FW = np.array([W.T @ T @ W for T in JB])
    return G, W, FG, FW

def zvec(a, b, lam=(1.0, 1.0)):
    """z = (Lam, B Lam) with Lam = lam0 J + lam1 D."""
    return np.concatenate([lam[0] * vJ + lam[1] * vD, a * lam[0] * vJ + b * lam[1] * vD])

def joint_start(C):
    """Strictly feasible T0 = -2<X,Y> + e(|X|^2+|Y|^2)."""
    Z = np.zeros((36, 36))
    lam = np.linalg.eigvalsh(C)
    e = 0.5 * 2 * lam.min() / (1 + lam.max() ** 2)
    T0 = np.block([[e * I36, -I36], [-I36, e * I36]])
    y0 = np.array([np.sum(T0 * B) for B in JB])
    assert np.abs(np.tensordot(y0, JB, axes=1) - T0).max() < 1e-9
    return y0

def joint_exclude(C, a, b, setup=None, tmax=1e9, verbose=False, lam=(1.0, 1.0)):
    """max T(z) over normalised feasible T; >0 certifies that (a,b) is excluded."""
    if setup is None:
        setup = joint_setup(C)
    G, W, FG, FW = setup
    z = zvec(a, b, lam)
    c = np.array([z @ T @ z for T in JB])
    blocks = [LMI(np.zeros((36, 36)), FG), LMI(np.zeros((36, 36)), FW)]
    p = len(JB)
    y0 = joint_start(C)
    y0 = 0.5 * y0 / np.abs(y0).max()
    Lin = np.vstack([np.eye(p), -np.eye(p)]); lin0 = np.ones(2 * p)
    y, val, gap = solve(c, blocks, y0, lin0=lin0, Lin=Lin, tmax=tmax, verbose=verbose)
    return val, y

if __name__ == "__main__":
    from elas import cubic
    C = cubic(1, 1, 0.5)
    val, Q = energy_test(C, +1, +1, 0.0, 1.0, verbose=False)
    print("strain-only bound on m:", val / 10, " (Astra: 0.3205296225)")
    val, Q = energy_test(C, +1, -1, 0.0, 1.0)
    print("stress-only bound: 5/b >=", val, " => m <=", 5 / (2 * val), "(Voigt 0.35)")
