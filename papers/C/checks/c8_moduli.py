"""Section 8 (The moduli) and the formal statements of Section 9."""
import itertools
import math

import numpy as np
import sympy as sp

from common import (B_f, C_matrix, D_matrix, Pi0, Pi_dir, _BASES, check, close, iso_eigs, m_of, op_matrix, psd,
                    rand_spd, require, sqrtm_psd, unit, vec)
from discrete import const_fields, field_projector, range_basis, response_Z

R = sp.Rational


def printed_ends(d, kappa, mu, f):
    b = sp.Rational(2 * (d - 1), d) * mu
    s = kappa * mu / (kappa + 2 * mu) if d == 2 else mu * (9 * kappa + 8 * mu) / (6 * (kappa + 2 * mu))
    return b, s, f * kappa * b / (b + (1 - f) * kappa), f * mu * s / (s + (1 - f) * mu), (kappa + (1 - f) * b) / f, (mu + (1 - f) * s) / f


def rotation_op(rho, d):
    return op_matrix(lambda E: rho @ E @ rho.T, d)


def rand_rot(rng, d):
    Q, Rr = np.linalg.qr(rng.normal(size=(d, d)))
    Q = Q * np.sign(np.diag(Rr))
    if np.linalg.det(Q) < 0:
        Q[:, 0] *= -1
    return Q


@check("s8_rotation", "a rotation acts on V by E -> rho E rho^T, commutes with D and sends Pi_n to Pi_{rho n}; Pi_0 is isotropic")
def _():
    rng = np.random.default_rng(801)
    for d in (2, 3):
        for phase in ("void", "rigid"):
            Dm = D_matrix(d, *rng.uniform(0.3, 3, 2), phase)
            P0 = Pi0(Dm, phase, d)
            for _ in range(10):
                rho = rand_rot(rng, d)
                Rm = rotation_op(rho, d)
                close(Rm @ Rm.T, np.eye(m_of(d)), 1e-12, "orthogonal on V")
                close(Rm @ Dm, Dm @ Rm, 1e-12, "commutes with D")
                n = unit(rng, d)
                close(Rm @ Pi_dir(n, Dm, phase) @ Rm.T, Pi_dir(rho @ n, Dm, phase), 1e-11, "Pi_{rho n}")
                close(Rm @ P0 @ Rm.T, P0, 1e-11, "Pi_0 isotropic")
    return "ok"


def _P0_exact(d, kappa, mu):
    """The eigenvalues of P_0 = Id - Pi_0 (void), from the formula of Proposition 'Fourth moments' with the exact
    sphere average of n^4, (delta delta + delta delta + delta delta)/(d(d+2))."""
    b = sp.Rational(2 * (d - 1), d) * mu
    W = lambda i, j, k, l: (sp.KroneckerDelta(i, j) * sp.KroneckerDelta(k, l) + sp.KroneckerDelta(i, k) * sp.KroneckerDelta(j, l)
                            + sp.KroneckerDelta(i, l) * sp.KroneckerDelta(j, k)) / (d * (d + 2))
    Nm = sp.Matrix(d, d, lambda i, j: sum(W(i, j, k, k) for k in range(d)))
    out = []
    Gs = [sp.eye(d) / sp.sqrt(d), sp.diag(*([1, -1] + [0] * (d - 2))) / sp.sqrt(2)]
    for G, scale in zip(Gs, (sp.sqrt(d * kappa), sp.sqrt(2 * mu))):
        Z = scale * G  # C^{1/2} G for G on I or trace-free
        ZWZ = sum(W(i, j, k, l) * Z[i, j] * Z[k, l] for i, j, k, l in itertools.product(range(d), repeat=4))
        out.append(sp.simplify((Z * Z * Nm).trace() / mu - (1 / mu - 1 / (kappa + b)) * ZWZ))
    return out, b


@check("s8_p_r_exact", "proof of Theorem 'The rectangles': p = kappa/(kappa+b), r = (d-p)/(d(d+1)/2-1), b = kappa(1/p - 1), s = mu(1/r - 1), from the exact isotropic fourth moment (symbolic, d = 2, 3)")
def _():
    k, mu = sp.symbols("kappa mu", positive=True)
    for d in (2, 3):
        (p, r), b = _P0_exact(d, k, mu)
        require(sp.simplify(p - k / (k + b)) == 0, "p")
        require(sp.simplify(r - (d - p) / (sp.Rational(d * (d + 1), 2) - 1)) == 0, "r")
        bb, s, *_ = printed_ends(d, k, mu, sp.Symbol("f"))
        require(sp.simplify(bb - k * (1 / p - 1)) == 0, "b")
        require(sp.simplify(s - mu * (1 / r - 1)) == 0, "s")
    return "ok"


@check("s8_p_r_direct", "the eigenvalues p and r of P_0, computed by quadrature of directly computed projections (random kappa, mu); each projection has trace d")
def _():
    rng = np.random.default_rng(802)
    for d in (2, 3):
        for _ in range(5):
            kappa, mu = rng.uniform(0.2, 5, 2)
            Cm = C_matrix(d, kappa, mu)
            P0 = np.eye(m_of(d)) - Pi0(Cm, "void", d)
            pI, pT = iso_eigs(P0, d)
            b = 2 * (d - 1) * mu / d
            p = kappa / (kappa + b)
            close([pI, pT], [p, (d - p) / (d * (d + 1) / 2 - 1)], 1e-12, "p, r")
            close(np.trace(np.eye(m_of(d)) - Pi_dir(unit(rng, d), Cm, "void")), d, 1e-12, "trace d")
    return "ok"


@check("s8_rect_ends_exact", "B_f(Pi_0) has eigenvalues d kappa f(1-p)/(1-fp) = d K_f, 2 mu f(1-r)/(1-fr) = 2 M_f (void) and (1/d kappa) fp/(1-f+fp) = 1/(d K^f), (1/2mu) fr/(1-f+fr) = 1/(2 M^f) (rigid) (symbolic)")
def _():
    k, mu, f = sp.symbols("kappa mu f", positive=True)
    q = (1 - f) / f
    for d in (2, 3):
        (p, r), b = _P0_exact(d, k, mu)
        _, s, Kf, Mf, Kr, Mr = printed_ends(d, k, mu, f)
        e = lambda D, pi: D * pi / (pi + q)
        require(sp.simplify(e(d * k, 1 - p) - d * k * f * (1 - p) / (1 - f * p)) == 0, "void I form")
        require(sp.simplify(e(d * k, 1 - p) - d * Kf) == 0, "void K_f")
        require(sp.simplify(e(2 * mu, 1 - r) - 2 * mu * f * (1 - r) / (1 - f * r)) == 0, "void trace-free form")
        require(sp.simplify(e(2 * mu, 1 - r) - 2 * Mf) == 0, "void M_f")
        require(sp.simplify(e(1 / (d * k), p) - f * p / (d * k * (1 - f + f * p))) == 0, "rigid I form")
        require(sp.simplify(e(1 / (d * k), p) - 1 / (d * Kr)) == 0, "rigid K^f")
        require(sp.simplify(e(1 / (2 * mu), r) - 1 / (2 * Mr)) == 0, "rigid M^f")
    return "ok"


@check("s8_rect_ends_direct", "the four ends K_f, M_f, K^f, M^f against B_f(Pi_0) computed from directly computed projections (random kappa, mu, f, d = 2, 3)")
def _():
    rng = np.random.default_rng(803)
    for d in (2, 3):
        for _ in range(8):
            kappa, mu, f = *rng.uniform(0.2, 5, 2), rng.uniform(0.05, 0.95)
            _, _, Kf, Mf, Kr, Mr = [float(v) for v in printed_ends(d, kappa, mu, f)]
            Bv = B_f(Pi0(C_matrix(d, kappa, mu), "void", d), f, C_matrix(d, kappa, mu))
            Br = B_f(Pi0(np.linalg.inv(C_matrix(d, kappa, mu)), "rigid", d), f, np.linalg.inv(C_matrix(d, kappa, mu)))
            ev, er = iso_eigs(Bv, d), iso_eigs(Br, d)
            close([ev[0] / d, ev[1] / 2], [Kf, Mf], 1e-10, "void")
            close([1 / (d * er[0]), 1 / (2 * er[1])], [Kr, Mr], 1e-9 * max(Kr, Mr), "rigid")
    return "ok"


@check("s8_rect_hashin_shtrikman", "K_f, M_f, K^f, M^f are the Hashin-Shtrikman bounds in their textbook two-phase form (in space, and the planar counterparts) with a void or rigid second phase")
def _():
    k, mu, f = sp.symbols("kappa mu f", positive=True)
    k2, m2 = sp.symbols("kappa2 mu2", positive=True)
    f2 = 1 - f
    hs = {3: (lambda: k + f2 / (1 / (k2 - k) + 3 * f / (3 * k + 4 * mu)),
              lambda: mu + f2 / (1 / (m2 - mu) + 6 * (k + 2 * mu) * f / (5 * mu * (3 * k + 4 * mu)))),
          2: (lambda: k + f2 / (1 / (k2 - k) + f / (k + mu)),
              lambda: mu + f2 / (1 / (m2 - mu) + f * (k + 2 * mu) / (2 * mu * (k + mu))))}
    for d in (2, 3):
        _, _, Kf, Mf, Kr, Mr = printed_ends(d, k, mu, f)
        hk, hm = hs[d][0](), hs[d][1]()
        require(sp.simplify(hk.subs(k2, 0) - Kf) == 0, "void bulk")
        require(sp.simplify(hm.subs(m2, 0) - Mf) == 0, "void shear")
        require(sp.simplify(sp.limit(hk, k2, sp.oo) - Kr) == 0, "rigid bulk")
        require(sp.simplify(sp.limit(hm, m2, sp.oo) - Mr) == 0, "rigid shear")
    return "d = 2, 3"


@check("s9_lean_P14", "Section 9, Milton.P14.Extreme: its interval ends d f kappa b/(b+(1-f)kappa), 2 f mu s/(s+(1-f)mu), f/(d(kappa+(1-f)b)), f/(2(mu+(1-f)s)) are d K_f, 2 M_f, 1/(d K^f), 1/(2 M^f); at f = 1: d kappa, 2 mu and their reciprocals")
def _():
    k, mu, f = sp.symbols("kappa mu f", positive=True)
    for d in (2, 3):
        b, s, Kf, Mf, Kr, Mr = printed_ends(d, k, mu, f)
        require(sp.simplify(d * f * k * b / (b + (1 - f) * k) - d * Kf) == 0, "x void")
        require(sp.simplify(2 * f * mu * s / (s + (1 - f) * mu) - 2 * Mf) == 0, "y void")
        require(sp.simplify(f / (d * (k + (1 - f) * b)) - 1 / (d * Kr)) == 0, "x rigid")
        require(sp.simplify(f / (2 * (mu + (1 - f) * s)) - 1 / (2 * Mr)) == 0, "y rigid")
        require(sp.simplify((d * Kf).subs(f, 1) - d * k) == 0 and sp.simplify((2 * Mf).subs(f, 1) - 2 * mu) == 0, "f = 1 void")
        require(sp.simplify((1 / (d * Kr)).subs(f, 1) - 1 / (d * k)) == 0 and sp.simplify((1 / (2 * Mr)).subs(f, 1) - 1 / (2 * mu)) == 0, "f = 1 rigid")
    return "ok"


@check("s8_p9", "Theorem 'Problems 9 and 10': K_f <= f kappa and M_f <= f mu; K_f -> kappa, M_f -> mu as f -> 1, increasingly; so every (K, M) in [0,kappa) x (0,mu) lies below (K_f, M_f) for some f < 1")
def _():
    k, mu, f = sp.symbols("kappa mu f", positive=True)
    for d in (2, 3):
        b, s, Kf, Mf, _, _ = printed_ends(d, k, mu, f)
        require(sp.simplify(f * k - Kf - f * k * (1 - f) * k / (b + (1 - f) * k)) == 0, "f kappa - K_f >= 0")
        require(sp.simplify(f * mu - Mf - f * mu * (1 - f) * mu / (s + (1 - f) * mu)) == 0, "f mu - M_f >= 0")
        require(sp.simplify(Kf.subs(f, 1) - k) == 0 and sp.simplify(Mf.subs(f, 1) - mu) == 0, "limits (continuous at f = 1)")
        dK = sp.simplify(sp.diff(Kf, f)); dM = sp.simplify(sp.diff(Mf, f))
        require(sp.simplify(dK - k * b * (b + k) / (b + (1 - f) * k) ** 2) == 0, "K_f increasing")
        require(sp.simplify(dM - mu * s * (s + mu) / (s + (1 - f) * mu) ** 2) == 0, "M_f increasing")
    rng = np.random.default_rng(804)
    for _ in range(100):
        d = int(rng.choice([2, 3])); kv, mv = rng.uniform(0.1, 5, 2)
        K, M = kv * rng.uniform(0, 0.999), mv * rng.uniform(0.001, 0.999)
        fv = 1 - 1e-6
        _, _, Kf, Mf, _, _ = [float(x) for x in printed_ends(d, kv, mv, fv)]
        require(K < Kf and M < Mf, "a fraction below one works")
    return "ok"


@check("s8_isotropic_moment", "proof of Theorem 3: the sphere average W_0 of n^4 is (delta delta + delta delta + delta delta)/(d(d+2)) and has N = I/d; P(W_0) is the average P_0 of the projections onto C^{1/2}J_n (computed directly); the self-adjoint operators on V that commute with all rotations are the multiples of the identity on I and on the trace-free matrices (a space of dimension 2), while in the plane the commuting operators form a space of dimension 3")
def _():
    from c3_bound import P_of_W, n4
    rng = np.random.default_rng(810)
    dims = []
    for d in (2, 3):
        pts, wts = __import__("common").sphere_rule(d)
        W0 = sum(w * n4(n) for n, w in zip(pts, wts))
        I = np.eye(d)
        W_exact = (np.einsum("ij,kl->ijkl", I, I) + np.einsum("ik,jl->ijkl", I, I) + np.einsum("il,jk->ijkl", I, I)) / (d * (d + 2))
        close(W0, W_exact, 1e-14, "the isotropic fourth moment")
        close(np.einsum("ijkk->ij", W0), I / d, 1e-14, "N = I/d")
        for _ in range(4):
            kappa, mu = rng.uniform(0.2, 4, 2)
            Cm = C_matrix(d, kappa, mu)
            close(P_of_W(W0, d, kappa, mu), np.eye(m_of(d)) - Pi0(Cm, "void", d), 1e-12, "P_0 = P(W_0)")
        # the commutant of the rotations acting on V
        m = m_of(d)
        rows = []
        for _ in range(4):
            Rm = rotation_op(rand_rot(rng, d), d)
            rows.append(np.kron(Rm, np.eye(m)) - np.kron(np.eye(m), Rm.T))  # X R - R X = 0, X flattened by rows
        A = np.vstack(rows)
        sv = np.linalg.svd(A, compute_uv=False)
        dim_all = int(np.sum(sv < 1e-10)) + max(0, m * m - len(sv))
        Sym = np.array([np.outer(np.eye(m)[a], np.eye(m)[b]) + np.outer(np.eye(m)[b], np.eye(m)[a]) for a in range(m) for b in range(a, m)]).reshape(-1, m * m).T
        sv2 = np.linalg.svd(A @ Sym, compute_uv=False)
        dim_sym = int(np.sum(sv2 < 1e-10)) + max(0, Sym.shape[1] - len(sv2))
        require(dim_sym == 2, f"self-adjoint commutant d={d}: {dim_sym}")
        require(dim_all == (3 if d == 2 else 2), f"commutant d={d}: {dim_all}")
        dims.append(f"d={d}: {dim_all} ({dim_sym} self-adjoint)")
    return "commutant dimensions " + ", ".join(dims)


# ---------------------------------------------------------------------------- the incompressible sheet

@check("s8_det_formula", "in the plane det tau = (tr tau)^2/4 - |dev tau|^2/2, and (8.2): |dev tau|^2/(2 mu) = (tr tau)^2/(4 kappa') + |dev tau|^2/(2 mu') - det tau/kappa' when 1/mu = 1/mu' + 1/kappa'; the companion (2mu, 2mu)")
def _():
    a, b_, c = sp.symbols("a b c", real=True)
    tau = sp.Matrix([[a, c], [c, b_]])
    tr = tau.trace(); dev = tau - tr / 2 * sp.eye(2)
    dn = sum(x ** 2 for x in dev)
    require(sp.expand(tau.det() - (tr ** 2 / 4 - dn / 2)) == 0, "det")
    kp, mp = sp.symbols("kappa' mu'", positive=True)
    mu = 1 / (1 / mp + 1 / kp)
    require(sp.simplify(dn / (2 * mu) - (tr ** 2 / (4 * kp) + dn / (2 * mp) - tau.det() / kp)) == 0, "(8.2)")
    m = sp.symbols("mu", positive=True)
    require(sp.simplify(1 / (1 / (2 * m) + 1 / (2 * m)) - m) == 0, "companion")
    # the compliance energy of the planar isotropic solid is (tr)^2/(4 kappa') + |dev|^2/(2 mu')
    Cm = C_matrix(2, 1.7, 0.6)
    rng = np.random.default_rng(805)
    for _ in range(10):
        T = rng.normal(size=(2, 2)); T = T + T.T
        v = vec(T)
        close(v @ np.linalg.inv(Cm) @ v, np.trace(T) ** 2 / (4 * 1.7) + np.sum((T - np.trace(T) / 2 * np.eye(2)) ** 2) / (2 * 0.6), 1e-12, "compliance")
    return "ok"


@check("s8_det_null_lagrangian", "(8.1) <det tau> = det <tau> for equilibrated planar stresses (an Airy trigonometric polynomial plus a constant), and not for a general field")
def _():
    rng = np.random.default_rng(806)
    N = 32
    x = np.arange(N) / N
    X1, X2 = np.meshgrid(x, x, indexing="ij")
    for _ in range(10):
        phi11 = np.zeros((N, N)); phi12 = np.zeros((N, N)); phi22 = np.zeros((N, N))
        for k1 in range(-3, 4):
            for k2 in range(-3, 4):
                a, b = rng.normal(size=2)
                th = 2 * np.pi * (k1 * X1 + k2 * X2)
                ph = a * np.cos(th) + b * np.sin(th)
                w = (2 * np.pi) ** 2
                phi11 += -w * k1 * k1 * ph; phi12 += -w * k1 * k2 * ph; phi22 += -w * k2 * k2 * ph
        H = rng.normal(size=(2, 2)); H = H + H.T
        t11, t12, t22 = H[0, 0] + phi22, H[0, 1] - phi12, H[1, 1] + phi11
        # divergence free by construction (Airy); check numerically by spectral derivatives
        kk = np.fft.fftfreq(N) * N * 2j * np.pi
        d1 = lambda u: np.real(np.fft.ifft(kk[:, None] * np.fft.fft(u, axis=0), axis=0))
        d2 = lambda u: np.real(np.fft.ifft(kk[None, :] * np.fft.fft(u, axis=1), axis=1))
        close(d1(t11) + d2(t12), 0, 1e-8, "equilibrium 1"); close(d1(t12) + d2(t22), 0, 1e-8, "equilibrium 2")
        mean = np.array([[t11.mean(), t12.mean()], [t12.mean(), t22.mean()]])
        close(np.mean(t11 * t22 - t12 ** 2), np.linalg.det(mean), 1e-9, "<det> = det<>")
    u = rng.normal(size=(N, N)); require(abs(np.mean(u * u) - np.mean(u) ** 2) > 1e-3, "a general field is different")
    return "ok"


def Delta_matrix(kp):
    Bs = _BASES[2]
    det = np.linalg.det
    return np.array([[(det(A + B) - det(A) - det(B)) / 2 / kp for B in Bs] for A in Bs])


def Phi(X, Dl):
    Xh = sqrtm_psd(X)
    return Xh @ np.linalg.inv(np.eye(len(X)) - Xh @ Dl @ Xh) @ Xh


@check("s8_Phi", "Lemma 'Translation': Delta has eigenvalues 1/(2kappa') on I and -1/(2kappa') on trace-free matrices; C'^{-1} - Delta is the incompressible compliance (PSD); Id - X^{1/2} Delta X^{1/2} >= (1-f) Id when 0 <= X <= f C'; Phi(X)^{-1} = X^{-1} - Delta (so Phi is injective); for singular X the function H:X^dagger H - H:Delta H is at least (1-f)H:X^dagger H on ran X and F:Phi(X)F is the value at 2F of its Legendre transform; Phi commutes with rotations; on isotropic X, 1/K = 1/K' - 1/kappa', 1/M = 1/M' + 1/kappa'")
def _():
    rng = np.random.default_rng(807)
    mu = 0.7; kp = 2 * mu
    Cp = C_matrix(2, kp, kp)
    Dl = Delta_matrix(kp)
    eI, eT = iso_eigs(Dl, 2)
    close([eI, eT], [1 / (2 * kp), -1 / (2 * kp)], 1e-14, "eigenvalues of Delta")
    Cinc = np.linalg.inv(Cp) - Dl
    psd(Cinc, 1e-14, "incompressible compliance")
    close(iso_eigs(Cinc, 2), [0, 1 / (2 * mu)], 1e-14, "eigenvalues 0 and 1/(2mu)")
    Ch = sqrtm_psd(Cp)
    for _ in range(50):
        f = rng.uniform(0.05, 0.95)
        Y = rng.normal(size=(3, 3)); Y = Y @ Y.T; Y /= np.max(np.linalg.eigvalsh(Y)) * rng.uniform(1, 1.5)
        X = f * Ch @ Y @ Ch
        Xh = sqrtm_psd(X)
        psd(np.eye(3) - Xh @ Dl @ Xh - (1 - f) * np.eye(3), 1e-12, "bound")
        close(np.linalg.inv(Phi(X, Dl)), np.linalg.inv(X) - Dl, 1e-7 * np.linalg.norm(np.linalg.inv(X)), "inverse")
        th = rng.uniform(0, 2 * np.pi)
        rho = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
        Rm = op_matrix(lambda E: rho @ E @ rho.T, 2)
        close(Phi(Rm @ X @ Rm.T, Dl), Rm @ Phi(X, Dl) @ Rm.T, 1e-9, "rotations")
        Kp, Mp = rng.uniform(0.01, 1) * f * kp, rng.uniform(0.01, 1) * f * kp
        I = vec(np.eye(2)) / np.sqrt(2)
        Xi = 2 * Kp * np.outer(I, I) + 2 * Mp * (np.eye(3) - np.outer(I, I))
        a, b = iso_eigs(Phi(Xi, Dl), 2)
        close([1 / (a / 2), 1 / (b / 2)], [1 / Kp - 1 / kp, 1 / Mp + 1 / kp], 1e-9, "isotropic moduli")
        # a singular X: on ran X the function H:X^dagger H - H:Delta H is at least (1-f) H:X^dagger H, and the value of
        # its Legendre transform at 2F, a maximum over ran X found by solving, is F:Phi(X)F
        rk = int(rng.integers(1, 3))
        Q = np.linalg.qr(rng.normal(size=(3, 3)))[0][:, :rk]
        Ys = Q @ np.diag(rng.uniform(0.1, 1, rk)) @ Q.T
        Xs = f * Ch @ Ys @ Ch
        Xs *= 1 / max(1.0, np.max(np.linalg.eigvalsh(np.linalg.inv(Ch) @ Xs @ np.linalg.inv(Ch))) / f)
        w_, U_ = np.linalg.eigh(Xs)
        U = U_[:, w_ > 1e-10]
        Xd = U @ np.diag(1 / w_[w_ > 1e-10]) @ U.T
        Mq = U.T @ (Xd - Dl) @ U
        require(np.min(np.linalg.eigvalsh(Mq - (1 - f) * U.T @ Xd @ U)) >= -1e-9, "at least (1-f) H:X^dagger H on ran X")
        F = rng.normal(size=3)
        y = np.linalg.solve(Mq, U.T @ F)
        close(2 * F @ U @ y - y @ Mq @ y, F @ Phi(Xs, Dl) @ F, 1e-9 * (1 + abs(F @ Phi(Xs, Dl) @ F)), "Legendre value at 2F")
    return "ok"


@check("s8_translation_discrete", "Lemmas 'Duality for the incompressible solid' and 'Translation' on discrete sheets: Q_inf by direct constrained minimisation equals its dual maximum over equilibrated stresses vanishing in the pores and equals Phi(T') for the companion (2mu, 2mu) response T' of the same cell")
def _():
    rng = np.random.default_rng(808)
    N, d, m = 11, 2, 3
    npts = N * N
    Pj = field_projector(N, d, np.eye(m), "J")
    Bc = range_basis(Pj)
    worst = 0
    for _ in range(3):
        mu = rng.uniform(0.3, 2)
        kp = 2 * mu
        chi = (rng.random(npts) < rng.uniform(0.5, 0.8)).astype(float)
        Cp = C_matrix(2, kp, kp)
        Bf = range_basis(field_projector(N, d, Cp, "J"))
        TZ, _ = response_Z(chi, Bf, m)
        Ch = sqrtm_psd(Cp)
        Tp = Ch @ TZ @ Ch
        # Q_inf: min 2 mu <chi |F+z|^2> over compatible mean-zero z with tr(F+z) = 0 on S
        S = np.where(chi > 0.5)[0]
        Aeq = Bc[S * m + 0] + Bc[S * m + 1]  # trace = coordinate 0 + coordinate 1 in the basis E11, E22, sqrt2 E12
        _, sv, Vt = np.linalg.svd(Aeq)
        Nn = Vt[int(np.sum(sv > 1e-10)):].T
        wts = np.repeat(np.sqrt(chi), m)
        Z0 = const_fields(npts, m)
        zs = []
        for a in range(m):
            F = np.eye(m)[a]
            rhs = -np.full(len(S), F[0] + F[1])
            cp, *_ = np.linalg.lstsq(Aeq, rhs, rcond=None)
            close(Aeq @ cp, rhs, 1e-10, "the incompressibility constraint can be met")
            y, *_ = np.linalg.lstsq(wts[:, None] * (Bc @ Nn), -(wts * (Z0 @ F + Bc @ cp)), rcond=None)
            zs.append(Z0 @ F + Bc @ (cp + Nn @ y))
        Zm = np.array(zs).T
        Q = 2 * mu * (Zm * np.repeat(chi, m)[:, None]).T @ Zm / npts
        # dual: equilibrated stresses supported on S
        ES = np.eye(npts * m)[:, np.repeat(chi > 0.5, m)]
        _, sv, Vt = np.linalg.svd(Pj @ ES)
        Yb = ES @ Vt[int(np.sum(sv > 1e-9)):].T
        Mn = Z0.T @ Yb / npts
        Iv = vec(np.eye(2)) / np.sqrt(2)
        Pdev = np.kron(np.eye(npts), np.eye(m) - np.outer(Iv, Iv))
        Gd = Yb.T @ Pdev @ Yb / npts
        Qdual = 2 * mu * Mn @ np.linalg.solve(Gd, Mn.T)
        worst = max(worst, close(Q, Qdual, 1e-8, "primal = dual"))
        worst = max(worst, close(Q, Phi(Tp, Delta_matrix(kp)), 1e-8, "Q_inf = Phi(T')"))
    return f"max error {worst:.1e}"


@check("s8_p11", "proof of Theorem 'Problem 11': for kappa' = mu' = b' = 2mu, s' = 2mu/3: K'_f = 2f mu/(2-f), M'_f = 2f mu/(4-3f), sent to f mu/(1-f) and f mu/(2-f), increasing; at f = 19/20, M = 9mu/10 corresponds to M' = 18mu/11 < M'_f = 38mu/23, and 9/10 < 19/21; f mu/(2-f) < mu tends to mu")
def _():
    mu, f = sp.symbols("mu f", positive=True)
    b, s, Kf, Mf, _, _ = (sp.simplify(v) for v in __import__("c1_results").rect_ends(2, 2 * mu, 2 * mu, f))
    require(sp.simplify(b - 2 * mu) == 0 and sp.simplify(s - 2 * mu / 3) == 0, "b', s'")
    require(sp.simplify(Kf - 2 * f * mu / (2 - f)) == 0 and sp.simplify(Mf - 2 * f * mu / (4 - 3 * f)) == 0, "K'_f, M'_f")
    kp = 2 * mu
    K = 1 / (1 / Kf - 1 / kp); M = 1 / (1 / Mf + 1 / kp)
    require(sp.simplify(K - f * mu / (1 - f)) == 0 and sp.simplify(M - f * mu / (2 - f)) == 0, "images")
    require(sp.simplify(((2 - f) / (2 * f * mu) - 1 / (2 * mu)) ** -1 - f * mu / (1 - f)) == 0, "printed form 1")
    require(sp.simplify(((4 - 3 * f) / (2 * f * mu) + 1 / (2 * mu)) ** -1 - f * mu / (2 - f)) == 0, "printed form 2")
    x = sp.symbols("x", positive=True)
    require(sp.simplify(sp.diff(1 / (1 / x - 1 / kp), x)) == sp.simplify(1 / (1 - x / kp) ** 2), "K increasing in K'")
    require(sp.simplify(sp.diff(1 / (1 / x + 1 / kp), x)) == sp.simplify(1 / (1 + x / kp) ** 2), "M increasing in M'")
    f0 = R(19, 20)
    Mp = 1 / (1 / (R(9, 10) * mu) - 1 / kp)
    require(sp.simplify(Mp - R(18, 11) * mu) == 0, f"M' = {Mp}")
    require(sp.simplify(Mf.subs(f, f0) - R(38, 23) * mu) == 0, "M'_f at 19/20")
    require(R(18, 11) < R(38, 23) and R(9, 10) < R(19, 21), "admissible")
    require(sp.simplify(M.subs(f, f0) - R(19, 21) * mu) == 0, "f mu/(2-f) at 19/20")
    require(sp.simplify(mu - f * mu / (2 - f) - 2 * mu * (1 - f) / (2 - f)) == 0 and sp.limit(f * mu / (2 - f), f, 1) == mu, "supremum mu, not attained")
    # an independent route: the planar Hashin-Shtrikman ends of Theorem 'The rectangles' as kappa -> infinity
    kap = sp.symbols("kappa", positive=True)
    _, _, Kfk, Mfk, _, _ = __import__("c1_results").rect_ends(2, kap, mu, f)
    require(sp.simplify(sp.limit(Kfk, kap, sp.oo) - f * mu / (1 - f)) == 0, "bulk end as kappa -> infinity")
    require(sp.simplify(sp.limit(Mfk, kap, sp.oo) - f * mu / (2 - f)) == 0, "shear end as kappa -> infinity")
    return "M' = 18mu/11 < 38mu/23; the ends agree with the kappa -> infinity limit of K_f, M_f"


@check("s8_small_identities", "proof of Lemma 'Duality': chi psi - (1-f)^{-1}<chi psi>(1-chi) has mean zero; proof of Proposition 'Lipschitz solids': for a rigid motion r(x) = c + Omega x the motion x -> r(x - lambda) + lambda differs from r by the constant lambda - Omega lambda; lambda.Omega lambda = 0 for skew Omega, so Omega lambda -> lambda forces lambda = 0")
def _():
    rng = np.random.default_rng(809)
    for _ in range(10):
        chi = (rng.random(500) < rng.uniform(0.2, 0.8)).astype(float)
        psi = rng.normal(size=500)
        f = chi.mean()
        rhs = chi * psi - np.mean(chi * psi) / (1 - f) * (1 - chi)
        close(rhs.mean(), 0, 1e-14, "mean zero")
    for d in (2, 3):
        Om = sp.Matrix(d, d, lambda i, j: 0 if i == j else (sp.Symbol(f"o{i}{j}") if i < j else -sp.Symbol(f"o{j}{i}")))
        lam = sp.Matrix(sp.symbols(f"l1:{d+1}", real=True))
        require(sp.expand((lam.T * Om * lam)[0]) == 0, "skew")
        require(sp.expand((lam.T * (lam - Om * lam))[0] - (lam.T * lam)[0]) == 0, "|lambda|^2 = lambda.(lambda - Omega lambda)")
        cc = sp.Matrix(sp.symbols(f"c1:{d+1}", real=True)); x = sp.Matrix(sp.symbols(f"x1:{d+1}", real=True))
        r = lambda y: cc + Om * y
        require(sp.expand(r(x - lam) + lam - r(x) - (lam - Om * lam)) == sp.zeros(d, 1), "the shifted rigid motion")
    return "ok"
