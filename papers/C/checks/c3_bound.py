"""Section 3 (The bound and the laminates that attain it)."""
import itertools
import math

import numpy as np
import sympy as sp
from scipy.optimize import nnls

from common import (B_f, C_matrix, D_matrix, J_cols, L_cols, N_cols, Pi0, Pi_dir, check, close, layer, m_of, mat,
                    orth, proj, psd, rand_spd, require, sqrtm_psd, sym_outer, unit, vec, _BASES)
from discrete import field_projector, moment_Pi, range_basis, response_Z

R = sp.Rational


def rand_moment(rng, d, Dm, phase, k=None):
    k = k or rng.integers(1, 7)
    w = rng.dirichlet(np.ones(k))
    ns = [unit(rng, d) for _ in range(k)]
    return sum(wi * Pi_dir(n, Dm, phase) for wi, n in zip(w, ns)), w, ns


@check("s3_bound_expansion", "the expansion of <(1-eta)|Z+g|^2> in the proof of Lemma 'The bound' (random discrete fields)")
def _():
    rng = np.random.default_rng(301)
    worst = 0
    for m in (3, 6):
        for _ in range(20):
            npts = 200
            eta = (rng.random(npts) < rng.uniform(0.2, 0.8)).astype(float)
            phi = eta.mean()
            g = rng.normal(size=(npts, m)); g -= g.mean(0)
            Z, p = rng.normal(size=m), rng.normal(size=m)
            lhs = np.mean((1 - eta) * np.sum((Z + g) ** 2, 1))
            rhs = (Z @ Z + np.mean(np.sum(g * g, 1)) + 2 * phi * p @ Z + phi * p @ p + 2 * np.mean(eta * (g @ p))
                   - np.mean(eta * np.sum((Z + g + p) ** 2, 1)))
            worst = max(worst, close(lhs, rhs, 1e-11, "expansion"))
    return f"max error {worst:.1e}"


@check("s3_bound_minimum", "min over p of |Z|^2 + 2 phi p:Z + phi p:(phi Id + f Pi)p is Z:[Id - q(Pi+q Id)^{-1}]Z at p = -(phi Id + f Pi)^{-1} Z")
def _():
    rng = np.random.default_rng(302)
    for d in (2, 3):
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            m = m_of(d)
            for _ in range(10):
                Pi, *_ = rand_moment(rng, d, Dm, phase)
                f = rng.uniform(0.05, 0.95); phi = 1 - f; q = phi / f
                Z = rng.normal(size=m)
                obj = lambda p: Z @ Z + 2 * phi * p @ Z + phi * p @ (phi * np.eye(m) + f * Pi) @ p
                ps = -np.linalg.solve(phi * np.eye(m) + f * Pi, Z)
                val = Z @ (np.eye(m) - q * np.linalg.inv(Pi + q * np.eye(m))) @ Z
                close(obj(ps), val, 1e-11, "value")
                Dh = sqrtm_psd(Dm)
                F = np.linalg.solve(Dh, Z)
                close(F @ B_f(Pi, f, Dm) @ F, val, 1e-10, "F:B_f(Pi)F")
                for _ in range(20):
                    require(obj(ps + rng.normal(size=m) * 0.3) >= val - 1e-12, "not a minimum")
    return "d = 2, 3, void and rigid"


@check("s3_parseval_indicator", "sum over k != 0 of |eta^(k)|^2 = <eta^2> - <eta>^2 = f(1-f), so the weights of Pi sum to one")
def _():
    rng = np.random.default_rng(303)
    for d, N in ((2, 11), (3, 5)):
        chi = (rng.random(N ** d) < 0.4).astype(float)
        eh = np.fft.fftn((1 - chi).reshape((N,) * d)) / N ** d
        s = np.sum(np.abs(eh) ** 2) - abs(eh.flat[0]) ** 2
        f = chi.mean()
        close(s, f * (1 - f), 1e-13, "Parseval")
    return "ok"


@check("s3_bound_discrete_cells", "Lemma 'The bound': the response of discrete cells, computed by direct minimisation, satisfies 0 <= T <= B_f(Pi) with Pi from |eta^(k)|^2")
def _():
    rng = np.random.default_rng(304)
    out = []
    for d, N in ((2, 11), (3, 5)):
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.4, 2.5, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            m = m_of(d)
            Lt = "J" if phase == "void" else "N"
            Bf = range_basis(field_projector(N, d, Dm, Lt))
            require(Bf.shape[1] == (N ** d - 1) * (d if Lt == "J" else d * (d - 1) // 2), "dimension of the field space")
            for _ in range(2):
                chi = (rng.random(N ** d) < rng.uniform(0.3, 0.8)).astype(float)
                TZ, _ = response_Z(chi, Bf, m)
                Pi, wsum, f = moment_Pi(chi, N, d, Dm, Lt)
                close(wsum, f * (1 - f), 1e-12, "weights")
                Dh = sqrtm_psd(Dm)
                T = Dh @ TZ @ Dh
                psd(T, 1e-10, "T >= 0")
                lam = psd(B_f(Pi, f, Dm) - T, 1e-9, f"B_f(Pi) - T, d={d} {phase}")
                out.append(lam)
    return f"least eigenvalues of B_f(Pi)-T: min {min(out):.2e}"


@check("s3_schur_lmi", "Lemma 'The test set' (i): the block matrix (3.1) is PSD exactly when T <= B_f(Pi); the block alone admits T = -D")
def _():
    rng = np.random.default_rng(305)
    agree = 0
    for d in (2, 3):
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            m = m_of(d)
            Dhi = np.linalg.inv(sqrtm_psd(Dm))
            for _ in range(60):
                Pi, *_ = rand_moment(rng, d, Dm, phase)
                f = rng.uniform(0.05, 0.95)
                B = B_f(Pi, f, Dm)
                W = rng.normal(size=(m, m)); W = W @ W.T
                T = B - rng.uniform(-0.3, 1.0) * W / np.linalg.norm(W) * np.linalg.norm(B)
                blk = lambda T: np.block([[np.eye(m) - Dhi @ T @ Dhi, math.sqrt(1 - f) * np.eye(m)],
                                          [math.sqrt(1 - f) * np.eye(m), (1 - f) * np.eye(m) + f * Pi]])
                l1 = np.min(np.linalg.eigvalsh(blk(T)))
                l2 = np.min(np.linalg.eigvalsh(B - T))
                if abs(l2) > 1e-8:
                    require((l1 >= -1e-10) == (l2 >= 0), "LMI and order disagree")
                    agree += 1
                require(np.min(np.linalg.eigvalsh(blk(-Dm))) > 0, "T = -D passes the block")
    return f"{agree} random pairs agree"


@check("s3_testset_ii", "D^{-1/2} B_f(Pi) D^{-1/2} = Pi(Pi+q Id)^{-1}; B_f(Pi) <= fD; B_f(Pi) > 0 exactly when Pi > 0")
def _():
    rng = np.random.default_rng(306)
    for d in (2, 3):
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            m = m_of(d)
            Dhi = np.linalg.inv(sqrtm_psd(Dm))
            for k in (1, 2, 8):
                Pi, *_ = rand_moment(rng, d, Dm, phase, k)
                f = rng.uniform(0.05, 0.95); q = (1 - f) / f
                B = B_f(Pi, f, Dm)
                close(Dhi @ B @ Dhi, Pi @ np.linalg.inv(Pi + q * np.eye(m)), 1e-11, "normal form")
                psd(f * Dm - B, 1e-11, "B <= fD")
                rP = np.linalg.matrix_rank(Pi, 1e-9)
                rB = np.linalg.matrix_rank(B, 1e-9)
                require(rP == rB, f"rank of Pi {rP} vs rank of B {rB}")
    return "ranks agree for one, two and eight directions"


@check("s3_testset_iii", "Pi_0 (the sphere average of Pi_n) is positive definite; the J_n, and the N_n, have zero intersection")
def _():
    rng = np.random.default_rng(307)
    lams = []
    for d in (2, 3):
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            lams.append(np.min(np.linalg.eigvalsh(Pi0(Dm, phase, d))))
        for cols in (J_cols, N_cols):
            stack = np.vstack([np.eye(m_of(d)) - proj(cols(unit(rng, d))) for _ in range(12)])
            require(np.linalg.matrix_rank(stack, 1e-9) == m_of(d), "intersection is not zero")
    require(min(lams) > 1e-3, f"{lams}")
    for d in (2, 3):
        a, n, x = (sp.Matrix(sp.symbols(f"{c}1:{d+1}", real=True)) for c in "anx")
        E = (a * n.T + n * a.T) / 2
        require(sp.expand((x.T * E * x)[0] - (a.T * x)[0] * (n.T * x)[0]) == 0, "x.(a(.)n)x = (a.x)(n.x)")
    return f"least eigenvalue of Pi_0: {min(lams):.3f}"


@check("s3_lame", "kappa + b = lambda + 2 mu with lambda = kappa - 2 mu/d, b = 2(d-1) mu/d")
def _():
    k, mu, d = sp.symbols("kappa mu d", positive=True)
    require(sp.simplify(k + 2 * (d - 1) * mu / d - (k - 2 * mu / d + 2 * mu)) == 0, "identity")
    return "symbolic in d"


@check("s3_acoustic_tensor", "l^T Z = Zn and l^T C l = mu I + (kappa+b-mu) n n^T for l a = a(.)n")
def _():
    rng = np.random.default_rng(308)
    for d in (2, 3):
        kappa, mu = rng.uniform(0.3, 3, 2)
        b = 2 * (d - 1) * mu / d
        Cm = C_matrix(d, kappa, mu)
        for _ in range(10):
            n = unit(rng, d)
            Lm = J_cols(n)  # columns: l e_i
            Z = rng.normal(size=(d, d)); Z = Z + Z.T
            close(Lm.T @ vec(Z), Z @ n, 1e-12, "l^T Z = Zn")
            close(Lm.T @ Cm @ Lm, mu * np.eye(d) + (kappa + b - mu) * np.outer(n, n), 1e-12, "acoustic tensor")
    return "d = 2, 3"


def P_of_W(W, d, kappa, mu):
    """The matrix of G -> G:P(W)G of Proposition 'Fourth moments'."""
    b = 2 * (d - 1) * mu / d
    Nm = np.einsum("ijkk->ij", W)
    Bs = _BASES[d]
    m = len(Bs)
    Q = np.zeros((m, m))
    for a in range(m):
        for c in range(m):
            Za, Zc = Bs[a], Bs[c]
            Q[a, c] = (np.trace(Za @ Zc @ Nm) + np.trace(Zc @ Za @ Nm)) / 2 / mu \
                - (1 / mu - 1 / (kappa + b)) * np.einsum("ijkl,ij,kl->", W, Za, Zc)
    Ch = sqrtm_psd(C_matrix(d, kappa, mu))
    return Ch @ Q @ Ch


def n4(n):
    return np.einsum("i,j,k,l->ijkl", n, n, n, n)


@check("s3_moments_projection", "Proposition 'Fourth moments': P(n^4) equals the orthogonal projection onto C^{1/2}J_n computed by QR; (C^{-1/2}N_n)^perp = C^{1/2}J_n")
def _():
    rng = np.random.default_rng(309)
    worst = 0
    for d in (2, 3):
        for _ in range(30):
            kappa, mu = rng.uniform(0.2, 4, 2)
            n = unit(rng, d)
            Cm = C_matrix(d, kappa, mu)
            Ch = sqrtm_psd(Cm)
            Pdirect = proj(Ch @ J_cols(n))
            worst = max(worst, close(P_of_W(n4(n), d, kappa, mu), Pdirect, 1e-11, "projection formula"))
            Pn = proj(np.linalg.inv(Ch) @ N_cols(n))
            close(np.eye(m_of(d)) - Pn, Pdirect, 1e-11, "(C^{-1/2}N_n)^perp")
            close(Pi_dir(n, Cm, "void"), np.eye(m_of(d)) - Pdirect, 1e-11, "void Pi_n")
            close(Pi_dir(n, np.linalg.inv(Cm), "rigid"), Pdirect, 1e-11, "rigid Pi_n")
    return f"max error {worst:.1e}"


@check("s3_moments_measure", "for a measure on directions the average of Pi_n is Id - P(W) (void) and P(W) (rigid) with W its fourth moment, W in the set W")
def _():
    rng = np.random.default_rng(310)
    for d in (2, 3):
        for _ in range(10):
            kappa, mu = rng.uniform(0.2, 4, 2)
            k = rng.integers(1, 9)
            w = rng.dirichlet(np.ones(k)); ns = [unit(rng, d) for _ in range(k)]
            W = sum(wi * n4(n) for wi, n in zip(w, ns))
            close(np.einsum("iijj->", W), 1, 1e-12, "double trace")
            Qw = np.array([[np.einsum("ijkl,ij,kl->", W, A, B) for B in _BASES[d]] for A in _BASES[d]])
            psd(Qw, 1e-12, "Z:WZ >= 0")
            Cm = C_matrix(d, kappa, mu)
            Pv = sum(wi * Pi_dir(n, Cm, "void") for wi, n in zip(w, ns))
            Pr = sum(wi * Pi_dir(n, np.linalg.inv(Cm), "rigid") for wi, n in zip(w, ns))
            close(Pv, np.eye(m_of(d)) - P_of_W(W, d, kappa, mu), 1e-11, "void")
            close(Pr, P_of_W(W, d, kappa, mu), 1e-11, "rigid")
    return "d = 2, 3"


@check("s3_moments_hull", "W = conv{n^4}: random fully symmetric W with Z:WZ > 0 and double trace one are nonnegative combinations of n^4 (NNLS on a grid of directions)")
def _():
    rng = np.random.default_rng(311)
    worst = 0
    for d in (2, 3):
        if d == 2:
            a = np.linspace(0, np.pi, 721)[:-1]
            dirs = np.stack([np.cos(a), np.sin(a)], 1)
        else:
            k = 6000
            i = np.arange(k) + 0.5
            z = i / k  # upper hemisphere suffices since n^4 = (-n)^4
            ph = np.pi * (1 + 5 ** 0.5) * i
            r = np.sqrt(1 - z * z)
            dirs = np.stack([r * np.cos(ph), r * np.sin(ph), z], 1)
        A = np.array([n4(n).ravel() for n in dirs]).T
        S = np.zeros((d,) * 4)
        for i, j, k_, l in itertools.product(range(d), repeat=4):
            S[i, j, k_, l] = ((i == j) * (k_ == l) + (i == k_) * (j == l) + (i == l) * (j == k_)) / 3
        for _ in range(6):
            X = rng.normal(size=(d,) * 4)
            W = sum(X.transpose(p) for p in itertools.permutations(range(4))) / 24
            Qf = lambda W: np.array([[np.einsum("ijkl,ij,kl->", W, A_, B_) for B_ in _BASES[d]] for A_ in _BASES[d]])
            lam = np.min(np.linalg.eigvalsh(Qf(W)))
            lamS = np.min(np.linalg.eigvalsh(Qf(S)))
            W = W + (0.05 - lam) / lamS * S  # least eigenvalue of the form is now 0.05
            W = W / np.einsum("iijj->", W)
            psd(Qf(W), 1e-12, "W in the cone")
            x, res = nnls(A, W.ravel(), maxiter=20000)
            worst = max(worst, res / np.linalg.norm(W))
    require(worst < 1e-8, f"relative residual {worst:.2e}")
    return f"max relative residual {worst:.1e}"


# ---------------------------------------------------------------------------- Example 'Separate loads mislead'

def _mislead_basis():
    s2 = sp.sqrt(2)
    h = sp.eye(2) / s2
    d1 = sp.diag(1, -1) / s2
    d2 = sp.Matrix([[0, 1], [1, 0]]) / s2  # sqrt2 e1(.)e2
    return [h, d1, d2]


def _coords(E, basis):
    return sp.Matrix([sp.simplify((E * b).trace()) for b in basis])


@check("s3_mislead_setup", "Example 'Separate loads mislead': C = Id is kappa = mu = 1/2; the basis is orthonormal; Pi_n projects onto t(x)t with coordinates (1,cos2a,sin2a)/sqrt2; B_{1/2}(Pi) = Pi(Id+Pi)^{-1}; every moment has entry 1/2 on h and trace 1/2 on the shears")
def _():
    basis = _mislead_basis()
    G = sp.Matrix(3, 3, lambda i, j: (basis[i] * basis[j]).trace())
    require(sp.simplify(G - sp.eye(3)) == sp.zeros(3, 3), "orthonormal")
    a = sp.symbols("alpha", real=True)
    t = sp.Matrix([sp.cos(a), sp.sin(a)])
    c = _coords(t * t.T, basis)
    want = sp.Matrix([1, sp.cos(2 * a), sp.sin(2 * a)]) / sp.sqrt(2)
    require(all(sp.simplify(sp.expand_trig(c[i] - want[i])) == 0 for i in range(3)), "coordinates")
    Pt = c * c.T
    require(sp.simplify(Pt[0, 0] - R(1, 2)) == 0 and sp.simplify(Pt[1, 1] + Pt[2, 2] - R(1, 2)) == 0, "entries")
    rng = np.random.default_rng(312)
    Cm = C_matrix(2, 0.5, 0.5)
    close(Cm, np.eye(3), 1e-14, "C = Id")
    # in the basis of common.py: e11, e22, sqrt2 e12; map to (h, d1, d2)
    M = np.array([[1, 1, 0], [1, -1, 0], [0, 0, np.sqrt(2)]]) / np.sqrt(2)
    for _ in range(10):
        al = rng.uniform(0, np.pi)
        n = np.array([-np.sin(al), np.cos(al)])
        Pi = M @ Pi_dir(n, Cm, "void") @ M.T
        v = np.array([1, np.cos(2 * al), np.sin(2 * al)]) / np.sqrt(2)
        close(Pi, np.outer(v, v), 1e-12, "Pi_n")
        Pib, *_ = rand_moment(rng, 2, Cm, "void")
        B = B_f(Pib, 0.5, Cm)
        close(B, Pib @ np.linalg.inv(np.eye(3) + Pib), 1e-12, "B_{1/2}")
    return "ok"


@check("s3_mislead_region", "for T = diag(1/3,x,y): T <= B_{1/2}(Pi) iff T(Id-T)^{-1} <= Pi; feasible for some moment iff x/(1-x) + y/(1-y) <= 1/2; tangents at 0 and 90 deg with the weight w1/2 each and at +-45 deg with the weight w2/2 each give Pi = diag(1/2,w1/2,w2/2)")
def _():
    s2 = sp.sqrt(2)
    tan = lambda deg: sp.Matrix([1, sp.cos(2 * sp.pi * deg / 180), sp.sin(2 * sp.pi * deg / 180)]) / s2
    w1, w2 = sp.symbols("w1 w2", nonnegative=True)
    Pi = w1 / 2 * (tan(0) * tan(0).T + tan(90) * tan(90).T) + w2 / 2 * (tan(45) * tan(45).T + tan(-45) * tan(-45).T)
    require(sp.simplify(Pi.subs(w2, 1 - w1) - sp.diag(R(1, 2), w1 / 2, (1 - w1) / 2)) == sp.zeros(3, 3), "four tangents")
    x, y = sp.symbols("x y", positive=True)
    T = sp.diag(R(1, 3), x, y)
    M = sp.simplify(T * (sp.eye(3) - T).inv())
    require(sp.simplify(M - sp.diag(R(1, 2), x / (1 - x), y / (1 - y))) == sp.zeros(3, 3), "T(Id-T)^{-1}")
    # numerical: the region, decided by an exhaustive search over moments with h-row zero
    rng = np.random.default_rng(313)
    Cm = np.eye(3)
    hits = 0
    for _ in range(200):
        xv, yv = rng.uniform(0, 1 / 3, 2)
        Tn = np.diag([1 / 3, xv, yv])
        inside = xv / (1 - xv) + yv / (1 - yv) <= 0.5
        if inside:
            w1v = 2 * xv / (1 - xv); w2v = 1 - w1v
            Pin = np.diag([0.5, w1v / 2, w2v / 2])
            psd(Pin @ np.linalg.inv(np.eye(3) + Pin) - Tn, 1e-12, "sufficiency")
            hits += 1
        else:
            # necessity: Y = diag(0,1,1) has Y:Pi = 1/2 for every moment, Y:T(Id-T)^{-1} > 1/2
            Mn = Tn @ np.linalg.inv(np.eye(3) - Tn)
            require(Mn[1, 1] + Mn[2, 2] > 0.5, "certificate")
    # every moment: Y:Pi = 1/2 (checked on random tangents)
    for _ in range(50):
        al = rng.uniform(0, np.pi)
        v = np.array([1, np.cos(2 * al), np.sin(2 * al)]) / np.sqrt(2)
        close(v[1] ** 2 + v[2] ** 2, 0.5, 1e-14, "trace on shears")
    # operator monotone equivalence on random moments
    for _ in range(200):
        k = rng.integers(1, 6)
        als = rng.uniform(0, np.pi, k); w = rng.dirichlet(np.ones(k))
        Pin = sum(wi * np.outer(v, v) for wi, v in zip(w, [np.array([1, np.cos(2 * a), np.sin(2 * a)]) / np.sqrt(2) for a in als]))
        X = rng.normal(size=(3, 3)); X = X @ X.T; X = X / np.linalg.norm(X) * rng.uniform(0, 0.6)
        l1 = np.min(np.linalg.eigvalsh(Pin @ np.linalg.inv(np.eye(3) + Pin) - X))
        l2 = np.min(np.linalg.eigvalsh(Pin - X @ np.linalg.inv(np.eye(3) - X)))
        if min(abs(l1), abs(l2)) > 1e-9:
            require((l1 >= 0) == (l2 >= 0), "equivalence")
    return f"{hits} sampled points inside"


@check("s3_mislead_points", "diag(1/3,1/4,1/7) = B_{1/2}(diag(1/2,1/3,1/6)) is on the boundary of G_{1/2}; diag(1/3,1/4,1/5) is outside (exact)")
def _():
    Pi = sp.diag(R(1, 2), R(1, 3), R(1, 6))
    B = Pi * (sp.eye(3) + Pi).inv()
    require(B == sp.diag(R(1, 3), R(1, 4), R(1, 7)), f"{B}")
    s1 = R(1, 4) / (1 - R(1, 4)) + R(1, 7) / (1 - R(1, 7))
    s2 = R(1, 4) / (1 - R(1, 4)) + R(1, 5) / (1 - R(1, 5))
    require(s1 == R(1, 2) and s2 == R(7, 12) and s2 > R(1, 2), f"{s1}, {s2}")
    return f"sums {s1} (boundary) and {s2} > 1/2 (outside)"


@check("s3_mislead_single_loads", "for each single strain E the two principal tangents of E, equally weighted, give E:BE = |E|^2/3 >= E:TE for every T of the square")
def _():
    rng = np.random.default_rng(314)
    M = np.array([[1, 1, 0], [1, -1, 0], [0, 0, np.sqrt(2)]]) / np.sqrt(2)
    for _ in range(200):
        E = rng.normal(size=(2, 2)); E = E + E.T
        _, U = np.linalg.eigh(E)
        Pi = sum(0.5 * np.outer(vec(np.outer(u, u)), vec(np.outer(u, u))) for u in U.T)
        B = Pi @ np.linalg.inv(np.eye(3) + Pi)
        e = vec(E)
        close(e @ B @ e, e @ e / 3, 1e-12, "E:BE")
        Tc = M.T @ np.diag([1 / 3, 1 / 3, 1 / 3]) @ M  # the corner of the square
        require(e @ B @ e >= e @ Tc @ e - 1e-12, "larger")
        Tq = M.T @ np.diag([1 / 3, 1 / 4, 1 / 5]) @ M
        c = (e @ Tq @ e) / (e @ B @ e)
        require(0 <= c <= 1 + 1e-12, "multiple")
    return "200 random strains"


@check("s3_cube_scaling", "the rescalings of Lemma 'Inserting a cube' and of Step 4 in Section 7: e(l w(x/l)) = (e w)(x/l) and L(l^2 Psi(x/l)) = (L Psi)(x/l)")
def _():
    X = sp.symbols("x1:3", real=True)
    l = sp.symbols("ell", positive=True)
    Y = [x / l for x in X]
    w = [sp.Function(f"w{i}") for i in range(2)]
    for i in range(2):
        for j in range(2):
            e1 = (sp.diff(l * w[i](*Y), X[j]) + sp.diff(l * w[j](*Y), X[i])) / 2
            y = sp.symbols("y1:3")
            e0 = ((sp.diff(w[i](*y), y[j]) + sp.diff(w[j](*y), y[i])) / 2).subs(dict(zip(y, Y)))
            require(sp.simplify(e1 - e0) == 0, "strain scaling")
    y = sp.symbols("y1:3")
    phi = sp.sin(2 * y[0] + 3 * y[1]) * sp.exp(y[0] * y[1]) + y[0] ** 3 * y[1] + sp.cos(y[1]) ** 2  # a test potential
    for a, b in ((0, 0), (0, 1), (1, 1)):
        lhs = sp.diff(l ** 2 * phi.subs(dict(zip(y, Y)), simultaneous=True), X[a], X[b])
        rhs = sp.diff(phi, y[a], y[b]).subs(dict(zip(y, Y)), simultaneous=True)
        require(sp.simplify(lhs - rhs) == 0, "potential scaling")
    return "ok"


@check("s3_layer_fields", "(3.2): the quadratic part is t(1-t) j:((1-t)A+tB)j; the two-slab fields have means F and UF, jump in L_n, y1-y2 orthogonal to L_n, <z:y> = F:UF; the derivative of (3.2) in F is 2(t y1 + (1-t) y2); U = B at t = 0, A at t = 1")
def _():
    rng = np.random.default_rng(315)
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            for _ in range(10):
                A, B = rand_spd(rng, m), rand_spd(rng, m)
                n = unit(rng, d)
                Lc = orth(L_cols(n, phase))
                t = rng.uniform(0.05, 0.95)
                U = layer(A, B, t, Lc)
                F = rng.normal(size=m)
                M22 = Lc.T @ (t * (1 - t) * ((1 - t) * A + t * B)) @ Lc
                cj = -np.linalg.solve(M22, Lc.T @ (t * (1 - t) * (A - B)) @ F)
                j = Lc @ cj
                obj = lambda jj: t * (F + (1 - t) * jj) @ A @ (F + (1 - t) * jj) + (1 - t) * (F - t * jj) @ B @ (F - t * jj)
                close(obj(j), F @ U @ F, 1e-10, "minimum")
                jj = Lc @ rng.normal(size=Lc.shape[1])
                close(obj(j + jj) - obj(j), jj @ (t * (1 - t) * ((1 - t) * A + t * B)) @ jj, 1e-10, "quadratic part")
                z1, z2 = F + (1 - t) * j, F - t * j
                y1, y2 = A @ z1, B @ z2
                close(t * z1 + (1 - t) * z2, F, 1e-12, "mean z")
                close(Lc.T @ (y1 - y2), 0, 1e-10, "stationarity")
                close(t * y1 + (1 - t) * y2, U @ F, 1e-10, "mean y")
                close(t * z1 @ y1 + (1 - t) * z2 @ y2, F @ U @ F, 1e-10, "<z:y>")
                hstep = 1e-6  # the derivative of (3.2) in F, by central differences of the minimum itself
                grad = np.array([((F + hstep * E) @ U @ (F + hstep * E) - (F - hstep * E) @ U @ (F - hstep * E)) / (2 * hstep) for E in np.eye(m)])
                close(grad, 2 * (t * y1 + (1 - t) * y2), 1e-6 * (1 + np.abs(grad).max()), "derivative 2(t y1 + (1-t) y2)")
                close(layer(A, B, 1e-9, Lc), B, 1e-6, "t -> 0")
                close(layer(A, B, 1 - 1e-9, Lc), A, 1e-6, "t -> 1")
    return "d = 2, 3"


@check("s3_upper_identities", "proof of Lemma 'The upper responses': j = K^{-1}PHF, K = P - (1-t)PHP, Id - X' = t[H + (1-t)HPK^{-1}PH] and t(Id - X')^{-1} = H^{-1} - (1-t)P")
def _():
    rng = np.random.default_rng(316)
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            for _ in range(10):
                n = unit(rng, d)
                P = np.eye(m) - Pi_dir(n, Dm, phase)  # projection onto D^{1/2}L_n: the jump space in normalised coordinates
                Q = orth(P)
                X = rand_spd(rng, m); X = X / (np.max(np.linalg.eigvalsh(X)) * rng.uniform(1.1, 3))
                t = rng.uniform(0.05, 0.95)
                H = np.eye(m) - X
                Xn = layer(X, np.eye(m), t, Q)
                Kq = Q.T @ (t * np.eye(m) + (1 - t) * X) @ Q
                Kinv = Q @ np.linalg.inv(Kq) @ Q.T
                close(Q.T @ (P - (1 - t) * P @ H @ P) @ Q, Kq, 1e-12, "K")
                F = rng.normal(size=m)
                j = Kinv @ P @ H @ F
                obj = lambda jj: t * (F + (1 - t) * jj) @ X @ (F + (1 - t) * jj) + (1 - t) * (F - t * jj) @ (F - t * jj)
                close(obj(j), F @ Xn @ F, 1e-10, "minimiser")
                close(np.eye(m) - Xn, t * (H + (1 - t) * H @ P @ Kinv @ P @ H), 1e-10, "Id - X'")
                close(t * np.linalg.inv(np.eye(m) - Xn), np.linalg.inv(H) - (1 - t) * P, 1e-9, "inverse identity")
    return "d = 2, 3"


@check("s3_upper_recursion", "Lemma 'The upper responses': iterating the layer formula (3.2) from X_0 = 0 with t_i = v_i/v_{i-1} ends exactly at B_f(Pi), with second phase share prod t_i = 1-f; at every step X >= 0 and H = Id - X > 0 in the coordinates D^{-1/2} X D^{-1/2}")
def _():
    rng = np.random.default_rng(317)
    worst = 0
    cases = 0
    for d in (2, 3):
        m = m_of(d)
        for phase in ("void", "rigid"):
            for _ in range(12):
                kappa, mu = rng.uniform(0.2, 4, 2)
                Dm = D_matrix(d, kappa, mu, phase)
                Dhi = np.linalg.inv(sqrtm_psd(Dm))
                k = rng.integers(1, 7)
                w = rng.dirichlet(np.ones(k)); ns = [unit(rng, d) for _ in range(k)]
                f = rng.uniform(0.05, 0.95)
                X = np.zeros((m, m))
                v_prev, share = 1.0, 1.0
                for i in range(k):
                    v = 1 - f * np.sum(w[: i + 1])
                    t = v / v_prev
                    X = layer(X, Dm, t, orth(L_cols(ns[i], phase)))
                    Xn = Dhi @ X @ Dhi  # the material in the coordinates D^{-1/2} X D^{-1/2}
                    psd(Xn, 1e-10, "X >= 0 at every step")
                    require(np.min(np.linalg.eigvalsh(np.eye(m) - Xn)) > 1e-12, "H = Id - X > 0 at every step")
                    share *= t
                    v_prev = v
                Pi = sum(wi * Pi_dir(n, Dm, phase) for wi, n in zip(w, ns))
                close(share, 1 - f, 1e-12, "share")
                worst = max(worst, close(X, B_f(Pi, f, Dm), 1e-9 * np.linalg.norm(Dm), "laminate = B_f(Pi)"))
                cases += 1
    return f"{cases} laminates, max error {worst:.1e}"
