"""Section 2 (Cells, loads and two energy principles)."""
import itertools

import numpy as np
import sympy as sp

from common import (D_matrix, J_cols, N_cols, check, close, m_of, psd, require, sqrtm_psd)
from discrete import const_fields, field_projector, points, range_basis, response_Z


@check("s2_sym_norm", "|a(.)n|^2 = (|a|^2 + (a.n)^2)/2 >= |a|^2/2 for |n| = 1 (d = 2, 3, symbolic)")
def _():
    for d in (2, 3):
        a = sp.Matrix(sp.symbols(f"a1:{d+1}", real=True))
        n = sp.Matrix(sp.symbols(f"n1:{d+1}", real=True))
        M = (a * n.T + n * a.T) / 2
        lhs = sum(M[i, j] ** 2 for i in range(d) for j in range(d))
        nn = (n.T * n)[0]
        rhs = ((a.T * a)[0] * nn + (a.T * n)[0] ** 2) / 2
        require(sp.expand(lhs - rhs) == 0, f"d={d}")
    return "identity holds with |n|^2 kept symbolic"


@check("s2_N_is_J_perp", "N_n = {H: Hn = 0} is the orthogonal complement of J_n, of dimensions d(d-1)/2 and d")
def _():
    rng = np.random.default_rng(201)
    for d in (2, 3):
        for _ in range(20):
            n = rng.normal(size=d); n /= np.linalg.norm(n)
            Jc, Nc = J_cols(n), N_cols(n)
            require(np.linalg.matrix_rank(Jc) == d and Nc.shape[1] == d * (d - 1) // 2, "dimensions")
            close(Jc.T @ Nc, 0, 1e-12, "orthogonality")
    return "d = 2, 3"


@check("s2_work_identity", "(2.1) <z:y> = <z>:<y> for discrete compatible z and equilibrated y; the two mean-zero spaces are complementary")
def _():
    rng = np.random.default_rng(202)
    worst = 0
    for d, N in ((2, 9), (3, 5)):
        m = m_of(d)
        I = np.eye(m)
        Pj = field_projector(N, d, I, "J")
        Pn = field_projector(N, d, I, "N")
        npts = N ** d
        Z0 = const_fields(npts, m)
        mean0 = np.eye(npts * m) - Z0 @ Z0.T / npts
        worst = max(worst, close(Pj + Pn, mean0, 1e-10, "complementary projectors"))
        for _ in range(5):
            F, H = rng.normal(size=m), rng.normal(size=m)
            z = Z0 @ F + Pj @ rng.normal(size=npts * m)
            y = Z0 @ H + Pn @ rng.normal(size=npts * m)
            worst = max(worst, close(z @ y / npts, F @ H, 1e-10, "work identity"))
    return f"max error {worst:.1e}"


def _dual_case(d, N, phase, chi, rng):
    m = m_of(d)
    kappa, mu = rng.uniform(0.4, 2.5, 2)
    Dm = D_matrix(d, kappa, mu, phase)
    Dh = sqrtm_psd(Dm)
    Dhi = np.linalg.inv(Dh)
    Lt = "J" if phase == "void" else "N"
    Bf = range_basis(field_projector(N, d, Dm, Lt))
    TZ, Zf = response_Z(chi, Bf, m)
    A = Dh @ TZ @ Dh
    f = chi.mean()
    npts = N ** d
    # (i)
    psd(A, 1e-10, "A >= 0")
    psd(f * Dm - A, 1e-10, "A <= f D")
    # (ii): y_F = chi D z_F with z_F the minimiser; columns are F = D^{-1/2} e_a
    Dh_big = np.kron(np.eye(npts), Dh)
    Y = np.repeat(chi, m)[:, None] * (Dh_big @ Zf)
    Z0 = const_fields(npts, m)
    meanY = Z0.T @ Y / npts
    close(meanY, A @ Dhi, 1e-9, "mean of y_F = A F")
    G = field_projector(N, d, np.eye(m), Lt)  # plain projection onto mean-zero primal-type fields
    close(G @ Y, 0, 1e-9, "y_F is of dual type")
    Dinv_big = np.kron(np.eye(npts), np.linalg.inv(Dm))
    close(Y.T @ Dinv_big @ Y / npts, Dhi @ A @ Dhi, 1e-9, "cost of y_F = F:AF")
    # (iii), (iv): all dual fields
    S = np.repeat(chi > 0.5, m)
    ES = np.eye(npts * m)[:, S]
    _, s, Vt = np.linalg.svd(G @ ES)
    null = Vt[int(np.sum(s > 1e-9)):].T
    Yb = ES @ null
    Mn = Z0.T @ Yb / npts
    Cst = Yb.T @ Dinv_big @ Yb / npts
    for _ in range(20):
        c = rng.normal(size=Yb.shape[1])
        H, cost = Mn @ c, c @ Cst @ c
        F = rng.normal(size=m)
        require(F @ A @ F >= 2 * F @ H - cost - 1e-9, "(2.2) dual test")
    Ap = np.linalg.pinv(A, rcond=1e-9)
    w, U = np.linalg.eigh(A)
    ker = U[:, w < 1e-9 * w.max()]
    close(ker.T @ Mn, 0, 1e-8, "means of dual fields lie in ran A")
    for _ in range(5):
        H = A @ rng.normal(size=m)
        # least cost of a dual field of mean H, by a constrained minimisation
        K = np.block([[2 * Cst, Mn.T], [Mn, np.zeros((m, m))]])
        sol = np.linalg.lstsq(K, np.concatenate([np.zeros(len(Cst)), H]), rcond=None)[0]
        c = sol[: len(Cst)]
        close(Mn @ c, H, 1e-8, "constraint")
        close(c @ Cst @ c, H @ Ap @ H, 1e-7 * (1 + H @ Ap @ H), "least cost = H:A^+H")
    return int(len(ker.T))


@check("s2_dual_tests", "Lemma 'Dual tests' (i) to (iv) on discrete cells, void and rigid, a random cell and a striped one")
def _():
    rng = np.random.default_rng(203)
    N, d = 9, 2
    P = points(N, d)
    kers = []
    for phase in ("void", "rigid"):
        chi = (rng.random(N ** d) < 0.6).astype(float)
        kers.append(_dual_case(d, N, phase, chi, rng))
        chi = (P[:, 1] < 5).astype(float)  # layers: a singular response
        kers.append(_dual_case(d, N, phase, chi, rng))
    require(kers[1] > 0 and kers[3] > 0, f"striped cells should be singular: {kers}")
    return f"dimensions of ker A: {kers}"


# ---------------------------------------------------------------------------- stress potentials

def _pairs(d):
    return [(i, k) for i in range(d) for k in range(i + 1, d)]


def _generic_U(d, X):
    """The general U with the symmetries of Section 2: a symmetric matrix of functions over pairs."""
    P = _pairs(d)
    Sf = {}
    for a in range(len(P)):
        for b in range(a, len(P)):
            Sf[(a, b)] = Sf[(b, a)] = sp.Function(f"S{a}{b}")(*X)

    def U(i, k, j, l):
        if i == k or j == l:
            return 0
        s1, p1 = (1, P.index((i, k))) if i < k else (-1, P.index((k, i)))
        s2, p2 = (1, P.index((j, l))) if j < l else (-1, P.index((l, j)))
        return s1 * s2 * Sf[(p1, p2)]
    return U, len(Sf and {tuple(sorted(k)) for k in Sf})


def _LU(U, d, X):
    return sp.Matrix(d, d, lambda i, j: sum(sp.diff(U(i, k, j, l), X[k], X[l]) for k in range(d) for l in range(d)))


@check("s2_potential_L", "L Psi is symmetric and divergence free for every Psi with the stated symmetries (d = 2, 3); Psi has one component in the plane")
def _():
    out = []
    for d in (2, 3):
        X = sp.symbols(f"x1:{d+1}", real=True)
        U, ncomp = _generic_U(d, X)
        L = _LU(U, d, X)
        require(all(sp.simplify(L[i, j] - L[j, i]) == 0 for i in range(d) for j in range(d)), "symmetry")
        div = [sp.simplify(sum(sp.diff(L[i, j], X[j]) for j in range(d))) for i in range(d)]
        require(all(v == 0 for v in div), f"divergence {div}")
        out.append(ncomp)
    require(out[0] == 1, f"plane components {out[0]}")
    return f"independent components: {out[0]} (plane), {out[1]} (space)"


@check("s2_airy", "in the plane L Psi is the Airy stress (phi_22, -phi_12; -phi_12, phi_11) of phi = Psi_1212")
def _():
    X = sp.symbols("x1:3", real=True)
    U, _ = _generic_U(2, X)
    phi = U(0, 1, 0, 1)
    L = _LU(U, 2, X)
    A = sp.Matrix([[sp.diff(phi, X[1], 2), -sp.diff(phi, X[0], X[1])], [-sp.diff(phi, X[0], X[1]), sp.diff(phi, X[0], 2)]])
    require(sp.simplify(L - A) == sp.zeros(2, 2), "Airy")
    return "ok"


@check("s2_potential_quadratic", "Lemma 'Stress potentials' (ii): L Psi^H = H; the four terms give d(d+1), -(d+1), -(d+1), 2 times H_ij; symmetries of Psi^H")
def _():
    for d in (2, 3):
        X = sp.symbols(f"x1:{d+1}", real=True)
        Hs = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"h{min(i,j)}{max(i,j)}"))
        terms = [lambda i, k, j, l: X[k] * X[l] * Hs[i, j], lambda i, k, j, l: -X[i] * X[l] * Hs[k, j],
                 lambda i, k, j, l: -X[k] * X[j] * Hs[i, l], lambda i, k, j, l: X[i] * X[j] * Hs[k, l]]
        want = [d * (d + 1), -(d + 1), -(d + 1), 2]
        for T, w in zip(terms, want):
            L = sp.Matrix(d, d, lambda i, j: sum(sp.diff(T(i, k, j, l), X[k], X[l]) for k in range(d) for l in range(d)))
            require(sp.expand(L - w * Hs) == sp.zeros(d, d), f"term contribution d={d}")

        def UH(i, k, j, l):
            return sum(T(i, k, j, l) for T in terms) / (d * (d - 1))
        L = _LU(UH, d, X)
        require(sp.expand(L - Hs) == sp.zeros(d, d), f"L U^H = H, d={d}")
        for i, k, j, l in itertools.product(range(d), repeat=4):
            require(sp.expand(UH(i, k, j, l) + UH(k, i, j, l)) == 0, "antisymmetry in (i,k)")
            require(sp.expand(UH(i, k, j, l) + UH(i, k, l, j)) == 0, "antisymmetry in (j,l)")
            require(sp.expand(UH(i, k, j, l) - UH(j, l, i, k)) == 0, "pair exchange")
    return "d = 2, 3"


@check("s2_potential_fourier", "Lemma 'Stress potentials' (i): the Fourier formula for Psi has the symmetries, returns tau under -xi_k xi_l, |xi|^2|Psi^| <= 4|tau^|; and on a grid L Psi = tau")
def _():
    rng = np.random.default_rng(204)
    worst_ratio = 0
    for d in (2, 3):
        for _ in range(50):
            xi = rng.normal(size=d) * rng.uniform(0.5, 5)
            n = xi / np.linalg.norm(xi)
            Nc = N_cols(n)
            from common import mat
            tau = mat(Nc @ rng.normal(size=Nc.shape[1]), d)
            U = np.zeros((d,) * 4)
            for i, k, j, l in itertools.product(range(d), repeat=4):
                U[i, k, j, l] = -(tau[i, j] * xi[k] * xi[l] - tau[k, j] * xi[i] * xi[l] - tau[i, l] * xi[k] * xi[j]
                                  + tau[k, l] * xi[i] * xi[j]) / np.linalg.norm(xi) ** 4
            close(U + U.transpose(1, 0, 2, 3), 0, 1e-12, "antisymmetry (i,k)")
            close(U + U.transpose(0, 1, 3, 2), 0, 1e-12, "antisymmetry (j,l)")
            close(U - U.transpose(2, 3, 0, 1), 0, 1e-12, "pair exchange")
            back = -np.einsum("ikjl,k,l->ij", U, xi, xi)
            close(back, tau, 1e-11, "contraction")
            worst_ratio = max(worst_ratio, np.linalg.norm(xi) ** 2 * np.linalg.norm(U) / np.linalg.norm(tau))
    require(worst_ratio <= 4 + 1e-12, f"ratio {worst_ratio}")
    # a periodic equilibrated field on a grid: U from the formula, L by spectral differentiation
    d, N = 2, 15
    k = np.fft.fftfreq(N) * N
    K = np.stack(np.meshgrid(k, k, indexing="ij"), -1)
    th = np.zeros((N, N, 2, 2), complex)
    for a in range(N):
        for b in range(N):
            kv = K[a, b]
            if np.any(kv):
                t = np.array([-kv[1], kv[0]]) / np.linalg.norm(kv)
                th[a, b] = (rng.normal() + 1j * rng.normal()) * np.outer(t, t) * np.exp(-np.dot(kv, kv) / 20)
    tau = np.real(np.fft.ifftn(th, axes=(0, 1)))
    th = np.fft.fftn(tau, axes=(0, 1))
    Uh = np.zeros((N, N, 2, 2, 2, 2), complex)
    for a in range(N):
        for b in range(N):
            xi = K[a, b]
            if not np.any(xi):
                continue
            t = th[a, b]
            for i, kk, j, l in itertools.product(range(2), repeat=4):
                Uh[a, b, i, kk, j, l] = -(t[i, j] * xi[kk] * xi[l] - t[kk, j] * xi[i] * xi[l] - t[i, l] * xi[kk] * xi[j]
                                          + t[kk, l] * xi[i] * xi[j]) / np.dot(xi, xi) ** 2
    LUh = -np.einsum("abikjl,abk,abl->abij", Uh, K, K)
    LU = np.real(np.fft.ifftn(LUh, axes=(0, 1)))
    close(LU, tau - tau.mean((0, 1)), 1e-12, "grid reconstruction")
    return f"max |xi|^2|Psi^|/|tau^| = {worst_ratio:.3f}"


@check("s2_fourier_strain", "the Fourier coefficient of e(w) at k is i w^(k) (.) k")
def _():
    for d in (2, 3):
        X = sp.Matrix(sp.symbols(f"x1:{d+1}", real=True))
        k = sp.Matrix(sp.symbols(f"k1:{d+1}", real=True))
        wh = sp.Matrix(sp.symbols(f"w1:{d+1}"))
        ph = sp.exp(sp.I * (k.T * X)[0])
        w = wh * ph
        G = w.jacobian(X)
        e = (G + G.T) / 2
        want = sp.I * (wh * k.T + k * wh.T) / 2 * ph
        require(sp.simplify(e - want) == sp.zeros(d, d), "coefficient")
    return "ok"
