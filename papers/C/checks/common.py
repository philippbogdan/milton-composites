"""Shared helpers for the checks: a registry, assertions and linear algebra on Sym(d)."""
import itertools
import math

import numpy as np

REGISTRY = []


class CheckFail(Exception):
    pass


def check(name, what):
    """Register a check. The function returns a short string of what it measured."""
    def deco(fn):
        REGISTRY.append((name, what, fn))
        return fn
    return deco


def require(cond, msg):
    if not cond:
        raise CheckFail(msg)


def close(a, b, tol, msg):
    a = np.asarray(a, dtype=float)
    b = np.asarray(b, dtype=float)
    err = float(np.max(np.abs(a - b))) if a.size else 0.0
    if not err <= tol:
        raise CheckFail(f"{msg}: max error {err:.3e} > {tol:.1e}")
    return err


def psd(M, tol, msg):
    """Require M to be positive semidefinite up to tol; return the least eigenvalue."""
    M = np.asarray(M, dtype=float)
    lam = float(np.min(np.linalg.eigvalsh((M + M.T) / 2)))
    if lam < -tol:
        raise CheckFail(f"{msg}: least eigenvalue {lam:.3e}")
    return lam


# ----------------------------------------------------------------------------
# Sym(d) with the product A:B = tr(AB), in an orthonormal basis.

def sym_basis(d):
    """Orthonormal basis of Sym(d): E_ii, then (E_ij+E_ji)/sqrt2 for i<j."""
    B = []
    for i in range(d):
        E = np.zeros((d, d)); E[i, i] = 1.0; B.append(E)
    for i in range(d):
        for j in range(i + 1, d):
            E = np.zeros((d, d)); E[i, j] = E[j, i] = 1 / math.sqrt(2); B.append(E)
    return B


_BASES = {2: sym_basis(2), 3: sym_basis(3)}


def m_of(d):
    return d * (d + 1) // 2


def vec(E):
    d = E.shape[0]
    return np.array([np.sum(E * Bk) for Bk in _BASES[d]])


def mat(v, d):
    return sum(c * Bk for c, Bk in zip(v, _BASES[d]))


def op_matrix(fn, d):
    """Matrix in the orthonormal basis of a linear map E -> fn(E) on Sym(d)."""
    B = _BASES[d]
    return np.array([[np.sum(B[a] * fn(B[b])) for b in range(len(B))] for a in range(len(B))])


def C_matrix(d, kappa, mu):
    """C E = 2 mu dev E + kappa tr(E) I, built from its definition."""
    def C(E):
        tr = np.trace(E)
        return 2 * mu * (E - tr / d * np.eye(d)) + kappa * tr * np.eye(d)
    return op_matrix(C, d)


def sqrtm_psd(M):
    w, U = np.linalg.eigh((M + M.T) / 2)
    return (U * np.sqrt(np.clip(w, 0, None))) @ U.T


def inv_sqrtm(M):
    w, U = np.linalg.eigh((M + M.T) / 2)
    return (U / np.sqrt(w)) @ U.T


def sym_outer(a, n):
    """a (.) n = (a n^T + n a^T)/2."""
    return (np.outer(a, n) + np.outer(n, a)) / 2


def J_cols(n):
    """Columns spanning J_n = {a (.) n} in coordinates."""
    d = len(n)
    return np.array([vec(sym_outer(np.eye(d)[i], n)) for i in range(d)]).T


def orth(cols, tol=1e-10):
    U, s, _ = np.linalg.svd(cols, full_matrices=False)
    return U[:, s > tol * max(1.0, s.max() if s.size else 1.0)]


def complement(cols):
    """Orthonormal basis of the orthogonal complement of the span of cols."""
    m = cols.shape[0]
    U, s, _ = np.linalg.svd(cols, full_matrices=True)
    r = int(np.sum(s > 1e-10))
    return U[:, r:]


def N_cols(n):
    """N_n = {H : H n = 0}, computed as a null space (not as J_n^perp)."""
    d = len(n)
    # the map H -> H n on Sym(d), in coordinates
    M = np.array([mat(np.eye(m_of(d))[a], d) @ n for a in range(m_of(d))]).T
    _, s, Vt = np.linalg.svd(M, full_matrices=True)
    r = int(np.sum(s > 1e-10))
    return Vt[r:].T


def proj(cols):
    Q = orth(cols)
    return Q @ Q.T


def L_cols(n, phase):
    return J_cols(n) if phase == "void" else N_cols(n)


def D_matrix(d, kappa, mu, phase):
    Cm = C_matrix(d, kappa, mu)
    return Cm if phase == "void" else np.linalg.inv(Cm)


def Pi_dir(n, Dm, phase):
    """Pi_n: orthogonal projection onto (D^{1/2} L_n)^perp, computed directly."""
    Dh = sqrtm_psd(Dm)
    P = proj(Dh @ L_cols(n, phase))
    return np.eye(Dm.shape[0]) - P


def B_f(Pi, f, Dm):
    q = (1 - f) / f
    Dh = sqrtm_psd(Dm)
    m = Dm.shape[0]
    return Dh @ (np.eye(m) - q * np.linalg.inv(Pi + q * np.eye(m))) @ Dh


def layer(A, B, t, Lc):
    """Lambda_n^t(A,B) of (3.2): the minimum over j in span(Lc), computed by a Schur complement."""
    M11 = t * A + (1 - t) * B
    M12 = (t * (1 - t) * A - (1 - t) * t * B) @ Lc
    M22 = Lc.T @ (t * (1 - t) ** 2 * A + (1 - t) * t ** 2 * B) @ Lc
    return M11 - M12 @ np.linalg.solve(M22, M12.T)


def unit(rng, d):
    v = rng.normal(size=d)
    return v / np.linalg.norm(v)


def rand_spd(rng, m, lo=0.2):
    X = rng.normal(size=(m, m))
    return X @ X.T / m + lo * np.eye(m)


def sphere_rule(d, n=None):
    """Quadrature on the unit circle or sphere, exact for polynomials of degree <= 15 in n."""
    if d == 2:
        k = n or 24
        a = (np.arange(k) + 0.5) * 2 * np.pi / k
        return np.stack([np.cos(a), np.sin(a)], 1), np.full(k, 1.0 / k)
    k = n or 12
    x, w = np.polynomial.legendre.leggauss(k)
    ph = (np.arange(2 * k) + 0.5) * np.pi / k
    pts, wts = [], []
    for xi, wi in zip(x, w):
        r = math.sqrt(1 - xi * xi)
        for p in ph:
            pts.append([r * math.cos(p), r * math.sin(p), xi])
            wts.append(wi / 2 / (2 * k))
    return np.array(pts), np.array(wts)


def Pi0(Dm, phase, d):
    pts, w = sphere_rule(d)
    return sum(wi * Pi_dir(n, Dm, phase) for n, wi in zip(pts, w))


def iso_eigs(X, d):
    """Eigenvalues of an isotropic X on I and on trace-free matrices."""
    I = vec(np.eye(d)) / math.sqrt(d)
    dv = vec(np.diag([1.0, -1.0] + [0.0] * (d - 2))) / math.sqrt(2)
    return float(I @ X @ I), float(dv @ X @ dv)
