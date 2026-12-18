"""Section 6 (Proof of Theorem 'The G-closure')."""
import numpy as np
import sympy as sp

from common import (B_f, D_matrix, L_cols, Pi0, Pi_dir, check, close, layer, m_of, orth, psd, rand_spd, require,
                    sqrtm_psd, unit)
from discrete import field_projector, moment_Pi, range_basis, response_Z


def A_e(A, e):
    Ae = A @ e
    return A - np.outer(Ae, Ae) / (e @ Ae)


@check("s6_release_formula", "(6.1): A_e = A - (Ae)(x)(Ae)/(e:Ae) has F:A_eF = min_s (F+se):A(F+se) = max over H orthogonal to e of 2F:H - H:A^{-1}H; A_e e = 0, 0 <= A_e <= A, and A_e is the largest such tensor")
def _():
    rng = np.random.default_rng(601)
    for m in (3, 6):
        for _ in range(30):
            A = rand_spd(rng, m)
            e = unit(rng, m)
            Ae = A_e(A, e)
            close(Ae @ e, 0, 1e-12, "A_e e = 0")
            psd(Ae, 1e-12, "A_e >= 0"); psd(A - Ae, 1e-12, "A_e <= A")
            Q = orth(np.eye(m) - np.outer(e, e))  # basis of e^perp
            Mx = Q @ np.linalg.inv(Q.T @ np.linalg.inv(A) @ Q) @ Q.T  # the constrained maximum, as a quadratic form
            close(Mx, Ae, 1e-10, "max over H orthogonal to e")
            F = rng.normal(size=m)
            s = -(F @ A @ e) / (e @ A @ e)
            val = (F + s * e) @ A @ (F + s * e)
            close(val, F @ Ae @ F, 1e-10, "completed square")
            for ds in (-1e-3, 1e-3, 0.5):
                require((F + (s + ds) * e) @ A @ (F + (s + ds) * e) >= val - 1e-12, "minimum in s")
            # maximality: X >= 0, X <= A, Xe = 0 implies X <= A_e
            Mr = rng.normal(size=(m, m)); Mr = Q @ Q.T @ (Mr @ Mr.T) @ Q @ Q.T
            lo, hi = 0.0, 1e3
            for _ in range(80):
                c = (lo + hi) / 2
                (lo, hi) = (c, hi) if np.min(np.linalg.eigvalsh(A - c * Mr)) >= 0 else (lo, c)
            psd(Ae - lo * Mr, 1e-9, "largest below A annihilating e")
    return "m = 3, 6"


@check("s6_rank_one_update", "(6.2): (A^{-1} + beta e(x)e)^{-1} = A - beta/(1 + beta e:Ae) (Ae)(x)(Ae), with A_e at beta = infinity")
def _():
    rng = np.random.default_rng(602)
    for m in (3, 6):
        for _ in range(20):
            A = rand_spd(rng, m); e = unit(rng, m)
            Ae = A @ e
            for beta in (0.0, 0.3, 7.0, 1e3):
                lhs = np.linalg.inv(np.linalg.inv(A) + beta * np.outer(e, e))
                close(lhs, A - beta / (1 + beta * e @ Ae) * np.outer(Ae, Ae), 1e-9, "update")
            close(A - 1e12 / (1 + 1e12 * e @ Ae) * np.outer(Ae, Ae), A_e(A, e), 1e-9, "beta -> infinity")
    return "ok"


@check("s6_laminate_segment", "proof of Proposition 'joint': for e not in L_n, A and A_e are positive definite on L_n; the laminates L_n^t(A, A_e) lie between A_e and A, differ from A_e by multiples of (Ae)(x)(Ae) and cover the whole segment as t runs over [0,1]; (3.2) is monotone and L_n^t(X,X) = X")
def _():
    rng = np.random.default_rng(603)
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            for _ in range(6):
                A = rand_spd(rng, m); e = unit(rng, m)
                Ae = A_e(A, e)
                n = unit(rng, d)
                Lc = orth(L_cols(n, phase))
                require(np.linalg.norm(Lc.T @ e) < 1 - 1e-6, "e not in L_n")
                require(np.min(np.linalg.eigvalsh(Lc.T @ Ae @ Lc)) > 0, "A_e positive definite on L_n")
                v = A @ e
                cs = []
                for t in np.linspace(0, 1, 41):
                    U = layer(A, Ae, min(max(t, 1e-12), 1 - 1e-12), Lc)
                    psd(U - Ae, 1e-8, "above A_e"); psd(A - U, 1e-8, "below A")
                    c = (v @ (U - Ae) @ v) / (v @ v) ** 2
                    close(U - Ae, c * np.outer(v, v), 1e-7, "on the segment")
                    cs.append(c)
                cs = np.array(cs)
                require(np.all(np.diff(cs) >= -1e-9), "monotone in t")
                close([cs[0], cs[-1]], [0, 1 / (e @ A @ e)], 1e-6, "ends of the segment")
                cfun = lambda t: (v @ (layer(A, Ae, t, Lc) - Ae) @ v) / (v @ v) ** 2
                for target in rng.uniform(0, 1 / (e @ A @ e), 5):  # every point of the segment is reached
                    lo, hi = 1e-12, 1 - 1e-12
                    for _ in range(60):
                        mid = (lo + hi) / 2
                        lo, hi = (mid, hi) if cfun(mid) < target else (lo, mid)
                    close(cfun((lo + hi) / 2), target, 1e-7 / (e @ A @ e), "covers the segment")
                X = rand_spd(rng, m); Y = rand_spd(rng, m); P = rand_spd(rng, m) * 0.3
                t = rng.uniform(0.1, 0.9)
                close(layer(X, X, t, Lc), X, 1e-10, "Lambda(X,X) = X")
                psd(layer(X + P, Y, t, Lc) - layer(X, Y, t, Lc), 1e-10, "monotone in A")
                psd(layer(X, Y + P, t, Lc) - layer(X, Y, t, Lc), 1e-10, "monotone in B")
    return "d = 2, 3"


@check("s6_rank_one_path", "for 0 < T <= B: T^{-1} - B^{-1} >= 0, and adding its spectral terms beta e(x)e one at a time by (6.2), starting from B, ends at T")
def _():
    rng = np.random.default_rng(604)
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            Dm = D_matrix(d, *rng.uniform(0.3, 3, 2), phase)
            for _ in range(10):
                k = rng.integers(1, 6)
                w = rng.dirichlet(np.ones(k))
                Pi = sum(wi * Pi_dir(unit(rng, d), Dm, phase) for wi in w)
                Pi = 0.5 * Pi + 0.5 * Pi0(Dm, phase, d)
                B = B_f(Pi, rng.uniform(0.1, 0.9), Dm)
                Bh = np.linalg.cholesky(B)
                Y = rng.normal(size=(m, m)); Y = Y @ Y.T; Y /= np.max(np.linalg.eigvalsh(Y)) * rng.uniform(1.05, 2)
                T = Bh @ Y @ Bh.T
                Dl = np.linalg.inv(T) - np.linalg.inv(B)
                psd(Dl, 1e-8, "T^{-1} - B^{-1} >= 0")
                lam, V = np.linalg.eigh(Dl)
                A = B.copy()
                for beta, e in zip(lam, V.T):
                    Ae = A @ e
                    A = A - beta / (1 + beta * e @ Ae) * np.outer(Ae, Ae)
                close(A, T, 1e-8 * np.linalg.norm(T), "path ends at T")
    return "ok"


@check("s6_strict_interior", "(6.3): for singular T with T <= B_f(Pi), T_eps = (1-eps)T + (eps/2)B_0 satisfies 0 < T_eps < B_f((1-eps)Pi + eps Pi_0); B_f is concave in Pi")
def _():
    rng = np.random.default_rng(605)
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            Dm = D_matrix(d, *rng.uniform(0.3, 3, 2), phase)
            P0 = Pi0(Dm, phase, d)
            for _ in range(10):
                f = rng.uniform(0.1, 0.9)
                k = rng.integers(1, 4)
                Pi = sum(wi * Pi_dir(unit(rng, d), Dm, phase) for wi in rng.dirichlet(np.ones(k)))
                B = B_f(Pi, f, Dm)
                T = A_e(B, unit(rng, m)) if np.min(np.linalg.eigvalsh(B)) > 1e-9 else B
                require(np.min(np.linalg.eigvalsh(T)) < 1e-8, "T singular")
                B0 = B_f(P0, f, Dm)
                for eps in (0.5, 0.1, 0.01):
                    Te = (1 - eps) * T + eps / 2 * B0
                    require(np.min(np.linalg.eigvalsh(Te)) > 0, "T_eps > 0")
                    require(np.min(np.linalg.eigvalsh(B_f((1 - eps) * Pi + eps * P0, f, Dm) - Te)) > 0, "strict")
                Pi2 = sum(wi * Pi_dir(unit(rng, d), Dm, phase) for wi in rng.dirichlet(np.ones(3)))
                lam = rng.uniform(0, 1)
                psd(B_f(lam * Pi + (1 - lam) * Pi2, f, Dm) - lam * B_f(Pi, f, Dm) - (1 - lam) * B_f(Pi2, f, Dm), 1e-10, "concavity")
    return "ok"


@check("s6_exact_fraction", "proof of Theorem 'The G-closure': cubes of fraction g filling a share (1-f)/(1-g) give solid fraction exactly f; the added solid share (f-g)/(1-g) is at most 3 delta/(2(1-f)) when |g - (f - delta)| <= delta/2")
def _():
    f, g, dl = sp.symbols("f g delta", positive=True)
    s = (1 - f) / (1 - g)
    require(sp.simplify(s * g + (1 - s) - f) == 0, "exact fraction")
    require(sp.simplify((1 - s) - (f - g) / (1 - g)) == 0, "added share")
    bound = sp.simplify(((f - g) / (1 - g)).subs(g, f - 3 * dl / 2) - 3 * dl / (2 * (1 - f + 3 * dl / 2)))
    require(bound == 0, "worst case")
    return "added share <= 3 delta/(2(1-f))"


@check("s6_endpoints", "f = 1 gives the response D and f = 0 gives 0 (discrete cells, void and rigid)")
def _():
    rng = np.random.default_rng(606)
    for phase, Lt in (("void", "J"), ("rigid", "N")):
        Dm = D_matrix(2, *rng.uniform(0.3, 3, 2), phase)
        Bf = range_basis(field_projector(7, 2, Dm, Lt))
        T1, _ = response_Z(np.ones(49), Bf, 3)
        T0, _ = response_Z(np.zeros(49), Bf, 3)
        close(T1, np.eye(3), 1e-12, "f = 1")
        close(T0, 0, 1e-12, "f = 0")
    return "ok"


def response_delta(chi, Bf, m, M0, delta):
    """T_Z with Z:T_Z Z = min over g in span(Bf) of <chi |Z+g|^2 + delta (1-chi) (Z+g):M0(Z+g)>, by direct minimisation."""
    npts = len(chi)
    W = np.kron(np.diag(chi), np.eye(m)) + delta * np.kron(np.diag(1 - chi), M0)
    Zr = np.kron(np.ones((npts, 1)), np.eye(m))
    c, *_ = np.linalg.lstsq(Bf.T @ W @ Bf, -(Bf.T @ W @ Zr), rcond=None)
    Zf = Zr + Bf @ c
    T = Zf.T @ W @ Zf / npts
    return (T + T.T) / 2


@check("s6_nearly", "Section 6.4 on discrete cells (void and rigid, d = 2, 3): T_delta, computed by direct minimisation with delta D_0 on the second phase, decreases as delta decreases, to T; the field of the proof of Lemma 9, p = -(phi Id + f Pi)^{-1} Z and g = -P_F(eta p), has |p| <= |Z|/phi, ||g||^2 <= phi |p|^2, <|Z+g|^2> = |Z|^2 + ||g||^2 <= (1 + 1/phi)|Z|^2 and <chi |Z+g|^2> <= F:B_f(Pi)F; T_delta <= B_f(Pi) + c delta D with c = (1 + 1/phi) lambda_max(D^{-1/2} D_0 D^{-1/2})")
def _():
    rng = np.random.default_rng(607)
    ratios = []
    for d, N in ((2, 11), (3, 5)):
        m = m_of(d)
        for phase, Lt in (("void", "J"), ("rigid", "N")):
            Dm = D_matrix(d, *rng.uniform(0.3, 3, 2), phase)
            Dh = sqrtm_psd(Dm); Dhi = np.linalg.inv(Dh)
            Pm = field_projector(N, d, Dm, Lt)
            Bf = range_basis(Pm)
            npts = N ** d
            for _ in range(2):
                chi = (rng.random(npts) < rng.uniform(0.3, 0.8)).astype(float)
                eta = 1 - chi
                Pi, _, f = moment_Pi(chi, N, d, Dm, Lt)
                phi = 1 - f
                B = B_f(Pi, f, Dm)
                D0 = rand_spd(rng, m) * rng.uniform(0.2, 5)
                M0 = Dhi @ D0 @ Dhi
                c = (1 + 1 / phi) * np.max(np.linalg.eigvalsh(M0))
                T = Dh @ response_delta(chi, Bf, m, M0, 0.0) @ Dh
                prev = None
                errs = []
                for delta in (3.0, 1.0, 0.1, 1e-2, 1e-3, 1e-4, 1e-6, 1e-8, 1e-10):
                    Td = Dh @ response_delta(chi, Bf, m, M0, delta) @ Dh
                    lam = np.min(np.linalg.eigvalsh(B + c * delta * Dm - Td))
                    require(lam >= -1e-9, f"T_delta <= B_f(Pi) + c delta D fails at delta = {delta}: {lam:.2e}")
                    if prev is not None:
                        psd(prev - Td, 1e-9, "T_delta decreases as delta decreases")
                    psd(Td - T, 1e-9, "T_delta >= T")
                    errs.append(np.abs(Td - T).max())
                    prev = Td
                    # the least c that works at this delta, against the printed c
                    w, U = np.linalg.eigh(Dhi @ (Td - B) @ Dhi)
                    ratios.append(max(0.0, w.max()) / (c * delta))
                require(errs[-1] < 1e-6 * np.linalg.norm(Dm) and errs[-1] < 0.05 * errs[-2] < 0.05 * errs[-3], f"T_delta -> T: errors {errs[-3:]}")
                for _ in range(3):
                    F = rng.normal(size=m)
                    Z = Dh @ F
                    p = -np.linalg.solve(phi * np.eye(m) + f * Pi, Z)
                    require(np.linalg.norm(p) <= np.linalg.norm(Z) / phi * (1 + 1e-12), "|p| <= |Z|/phi")
                    g = -(Pm @ np.kron(eta, p))
                    gn = g @ g / npts
                    close(gn, f * phi * p @ (np.eye(m) - Pi) @ p, 1e-10, "||g||^2 = f phi p:(Id - Pi)p")
                    require(gn <= phi * p @ p * (1 + 1e-12), "||g||^2 <= phi |p|^2")
                    Zg = np.kron(np.ones(npts), Z) + g
                    sq = np.sum(Zg.reshape(npts, m) ** 2, 1)
                    close(np.mean(sq), Z @ Z + gn, 1e-10, "<|Z+g|^2> = |Z|^2 + ||g||^2")
                    require(np.mean(sq) <= (1 + 1 / phi) * Z @ Z * (1 + 1e-12), "<|Z+g|^2> <= (1+1/phi)|Z|^2")
                    require(np.mean(chi * sq) <= F @ B @ F + 1e-10, "the field reaches the bound")
                    for delta in (1.0, 1e-3):
                        Ed = np.mean(chi * sq) + delta * np.mean(eta * np.einsum("pa,ab,pb->p", Zg.reshape(npts, m), M0, Zg.reshape(npts, m)))
                        require(Ed <= F @ (B + c * delta * Dm) @ F + 1e-10, "the field in the cell with delta D_0")
    return f"the least constant that works is at most {max(ratios):.2f} c"
