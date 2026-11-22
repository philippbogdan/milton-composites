"""Rotation-invariant operators on V(x)V (multi-load fields) under X -> rho X rho^T."""
import numpy as np
from elas import gen6

def commutant36():
    """Orthonormal (Frobenius) basis of all 36x36 matrices commuting with the
    conjugation action.  Returns (sym, skew): arrays of shape (12,36,36), (4,36,36)."""
    gens = [np.kron(gen6(k), np.eye(6)) + np.kron(np.eye(6), gen6(k)) for k in range(3)]
    N = 36
    # Casimir-based: project via isotypic decomposition
    Cas = -sum(g @ g for g in gens)          # eigenvalues l(l+1)
    w, v = np.linalg.eigh(0.5 * (Cas + Cas.T))
    sym = []; skew = []
    for l in range(5):
        idx = np.where(np.abs(w - l * (l + 1)) < 1e-6)[0]
        Vl = v[:, idx]                        # isotypic component, dim m*(2l+1)
        m = len(idx) // (2 * l + 1)
        # commutant on this component: solve nullspace of commutators restricted
        gl = [Vl.T @ g @ Vl for g in gens]
        n = Vl.shape[1]
        rows = []
        for g in gl:
            # T g - g T = 0, vec row-major: (I (x) g^T ... ) use kron
            rows.append(np.kron(np.eye(n), g.T) - np.kron(g, np.eye(n)))
        A = np.vstack(rows)
        u, s, vt = np.linalg.svd(A)
        null = vt[np.sum(s > 1e-8):]
        assert null.shape[0] == m * m, (l, null.shape, m)
        for z in null:
            T = Vl @ z.reshape(n, n) @ Vl.T
            sym.append(0.5 * (T + T.T)); skew.append(0.5 * (T - T.T))
    def orth(mats):
        M = np.array([x.ravel() for x in mats])
        u, s, vt = np.linalg.svd(M, full_matrices=False)
        r = np.sum(s > 1e-8)
        return vt[:r].reshape(r, 36, 36)
    S = orth(sym); K = orth(skew)
    for g in gens:
        for T in list(S) + list(K):
            assert np.abs(T @ g - g @ T).max() < 1e-8
    return S, K

if __name__ == "__main__":
    S, K = commutant36()
    print(S.shape, K.shape)
