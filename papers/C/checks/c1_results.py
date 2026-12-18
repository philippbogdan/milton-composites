"""Section 1 (Results) and the abstract: the printed numbers."""
import itertools
import math

import numpy as np
import sympy as sp

from common import (B_f, C_matrix, D_matrix, J_cols, L_cols, Pi0, Pi_dir, check, close, iso_eigs, layer, m_of, mat, orth,
                    require, sqrtm_psd, sym_outer, unit, vec)
from discrete import field_projector, points, range_basis, response_Z

R = sp.Rational


def rect_ends(d, kappa, mu, f):
    """K_f, M_f, K^f, M^f exactly as printed in Theorem 'The rectangles' (with b and s)."""
    b = R(2 * (d - 1), d) * mu
    s = kappa * mu / (kappa + 2 * mu) if d == 2 else mu * (9 * kappa + 8 * mu) / (6 * (kappa + 2 * mu))
    Kf = f * kappa * b / (b + (1 - f) * kappa)
    Mf = f * mu * s / (s + (1 - f) * mu)
    Kr = (kappa + (1 - f) * b) / f
    Mr = (mu + (1 - f) * s) / f
    return b, s, Kf, Mf, Kr, Mr


@check("s1_C_eigenvalues", "C has eigenvalue d*kappa on I and 2*mu on trace-free matrices; C = Id means (kappa,mu) = (1/d,1/2)")
def _():
    rng = np.random.default_rng(101)
    for d in (2, 3):
        kappa, mu = rng.uniform(0.3, 3, 2)
        Cm = C_matrix(d, kappa, mu)
        I = vec(np.eye(d))
        close(Cm @ I, d * kappa * I, 1e-12, "eigenvalue on I")
        E = rng.normal(size=(d, d)); E = E + E.T; E -= np.trace(E) / d * np.eye(d)
        close(Cm @ vec(E), 2 * mu * vec(E), 1e-12, "eigenvalue on trace-free")
        close(C_matrix(d, 1 / d, 0.5), np.eye(d * (d + 1) // 2), 1e-14, "C = Id")
    return "d = 2, 3"


@check("s1_rect_exact_C_Id", "(kappa,mu)=(1/3,1/2), f=1/2, d=3: rectangles [0,2/15]x[0,7/44] and [4/3,inf]x[23/16,inf] (exact)")
def _():
    b, s, Kf, Mf, Kr, Mr = rect_ends(3, R(1, 3), R(1, 2), R(1, 2))
    require(b == R(2, 3) and s == R(7, 16), f"b = {b}, s = {s}")
    got = (Kf, Mf, Kr, Mr)
    want = (R(2, 15), R(7, 44), R(4, 3), R(23, 16))
    require(got == want, f"got {got}")
    return f"K_f={Kf}, M_f={Mf}, K^f={Kr}, M^f={Mr}"


@check("s1_rect_direct_C_Id", "the same four ends from B_f(Pi_0), Pi_0 the sphere average of directly computed projections")
def _():
    d, kappa, mu, f = 3, 1 / 3, 1 / 2, 1 / 2
    out = []
    for phase in ("void", "rigid"):
        Dm = D_matrix(d, kappa, mu, phase)
        B = B_f(Pi0(Dm, phase, d), f, Dm)
        eI, eT = iso_eigs(B, d)
        close(B, B.T, 1e-13, "symmetry")
        if phase == "void":
            close([eI / 3, eT / 2], [2 / 15, 7 / 44], 1e-12, "void (kappa*, mu*)")
            out.append(f"void ({eI/3:.12f}, {eT/2:.12f})")
        else:
            close([1 / (3 * eI), 1 / (2 * eT)], [4 / 3, 23 / 16], 1e-11, "rigid (kappa*, mu*)")
            out.append(f"rigid ({1/(3*eI):.12f}, {1/(2*eT):.12f})")
    return "; ".join(out)


@check("s1_moment_counts", "the fourth moments are 5 numbers in the plane and 15 in space")
def _():
    c2 = len(list(itertools.combinations_with_replacement(range(2), 4)))
    c3 = len(list(itertools.combinations_with_replacement(range(3), 4)))
    require((c2, c3) == (5, 15), f"{(c2, c3)}")
    return f"{c2}, {c3}"


@check("s1_p11_numbers", "f/(2-f) = 4/5 at f = 8/9, = 0.8528 at f ~ 0.9206; at f = 19/20 it is 19/21 > 9/10")
def _():
    f = sp.symbols("f")
    s1 = sp.solve(sp.Eq(f / (2 - f), R(4, 5)), f)
    require(s1 == [R(8, 9)], f"{s1}")
    s2 = sp.solve(sp.Eq(f / (2 - f), R(8528, 10000)), f)[0]
    require(round(float(s2), 4) == 0.9206, f"{float(s2)}")
    v = R(19, 20) / (2 - R(19, 20))
    require(v == R(19, 21) and R(9, 10) < v, f"{v}")
    return f"f(4/5) = {s1[0]}, f(0.8528) = {float(s2):.6f}, f = 19/20 gives {v}"


@check("s1_dilation_not_a_jump", "a strain jumps across a wall by a (.) n, never by a dilation: det(a(.)n) <= 0 in the plane, rank <= 2 in space; a (.) n has the eigenvalues (a.n +- |a|)/2 (and 0 in space), and every strain with det < 0 in the plane, or indefinite with det = 0 in space, is some a (.) n")
def _():
    a1, a2, n1, n2 = sp.symbols("a1 a2 n1 n2", real=True)
    M = (sp.Matrix([a1, a2]) * sp.Matrix([[n1, n2]]) + sp.Matrix([n1, n2]) * sp.Matrix([[a1, a2]])) / 2
    require(sp.expand(M.det() + (a1 * n2 - a2 * n1) ** 2 / 4) == 0, "det formula")
    rng = np.random.default_rng(102)
    worst = np.inf
    for d in (2, 3):
        for _ in range(200):
            n = rng.normal(size=d); n /= np.linalg.norm(n)
            Jc = J_cols(n)
            c, *_ = np.linalg.lstsq(Jc, vec(np.eye(d)), rcond=None)
            worst = min(worst, np.linalg.norm(Jc @ c - vec(np.eye(d))))
            a = rng.normal(size=d)
            require(np.linalg.matrix_rank(sym_outer(a, n), 1e-12) <= 2, "rank")
    require(worst > 0.5, f"distance of I to J_n {worst}")
    # the converse: a strain with det < 0 in the plane, or indefinite with det = 0 in space, is a (.) n:
    # with eigenvalues l1 > 0 > l2 and x = sqrt(l1) e1, y = sqrt(-l2) e2 it is (x - y) (.) (x + y)
    for d in (2, 3):
        for _ in range(50):
            Q = np.linalg.qr(rng.normal(size=(d, d)))[0]
            lam = [rng.uniform(0.1, 2), -rng.uniform(0.1, 2)] + [0.0] * (d - 2)
            E = Q @ np.diag(lam) @ Q.T
            x, y = math.sqrt(lam[0]) * Q[:, 0], math.sqrt(-lam[1]) * Q[:, 1]
            n = (x + y) / np.linalg.norm(x + y)
            close(sym_outer((x - y) * np.linalg.norm(x + y), n), E, 1e-12, "a (.) n")
        for _ in range(50):
            a, n = rng.normal(size=d), unit(rng, d)
            ev = np.linalg.eigvalsh(sym_outer(a, n))
            close(sorted([ev[0], ev[-1]]), sorted([(a @ n - np.linalg.norm(a)) / 2, (a @ n + np.linalg.norm(a)) / 2]), 1e-12, "eigenvalues (a.n +- |a|)/2")
            require(ev[0] < 0 < ev[-1], "indefinite unless a is parallel to n")
    return f"min distance of I to J_n over samples {worst:.3f}; the strains a (.) n are exactly those with det <= 0 in the plane and, in space, the indefinite ones of zero determinant and the rank one ones"


@check("s1_jump_spaces", "across a plane of normal n a continuous piecewise affine displacement has its gradient jump a (x) n and its strain jump a (.) n in J_n")
def _():
    for d in (2, 3):
        n = sp.Matrix(sp.symbols(f"n1:{d+1}", real=True))
        G = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"G{i}{j}"))
        # continuity of x -> G x on the plane x.n = 0: G x = 0 for all x orthogonal to n; take n = e_1 after a rotation
        e1 = sp.eye(d)[:, 0]
        cond = [G * sp.eye(d)[:, j] for j in range(1, d)]
        sol = sp.solve([c for v in cond for c in v], [G[i, j] for i in range(d) for j in range(1, d)], dict=True)[0]
        Gs = G.subs(sol)
        a = Gs[:, 0]
        require(sp.simplify(Gs - a * e1.T) == sp.zeros(d, d), "gradient jump a (x) n")
        Ej = (Gs + Gs.T) / 2
        require(sp.simplify(Ej - (a * e1.T + e1 * a.T) / 2) == sp.zeros(d, d), "strain jump a (.) n")
    return "d = 2, 3"


@check("s9_lean_isotropic", "Section 9.1: isotropic D with kappa and mu means F:DF = 2mu|F|^2 + (kappa - 2mu/d)(tr F)^2, the form of C eps = 2mu dev eps + kappa (tr eps) I (symbolic, d = 2, 3)")
def _():
    k, mu = sp.symbols("kappa mu", positive=True)
    for d in (2, 3):
        F = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"F{min(i,j)}{max(i,j)}"))
        tr = F.trace()
        CF = 2 * mu * (F - tr / d * sp.eye(d)) + k * tr * sp.eye(d)
        form = sum(F[i, j] * CF[i, j] for i in range(d) for j in range(d))
        sq = sum(F[i, j] ** 2 for i in range(d) for j in range(d))
        require(sp.expand(form - (2 * mu * sq + (k - 2 * mu / d) * tr ** 2)) == 0, f"d = {d}")
    return "d = 2, 3"


@check("s1_poisson", "Theorem 'Problems 9 and 10', remark: at kappa_* = 0 the Poisson ratio is exactly -1, in the plane (kappa-mu)/(kappa+mu) and in space (3kappa-2mu)/(2(3kappa+mu))")
def _():
    k, mu = sp.symbols("kappa mu", nonnegative=True)
    # derive the Poisson ratio from the isotropic compliance: uniaxial stress e_1 e_1^T, nu = -eps_22/eps_11
    out = []
    for d in (2, 3):
        S = sp.diag(*([1] + [0] * (d - 1)))
        tr = S.trace()
        eps = (S - tr / d * sp.eye(d)) / (2 * mu) + tr / (d * d * k) * sp.eye(d)
        nu = sp.simplify(-eps[1, 1] / eps[0, 0])
        want = (k - mu) / (k + mu) if d == 2 else (3 * k - 2 * mu) / (2 * (3 * k + mu))
        require(sp.simplify(nu - want) == 0, f"Poisson ratio d={d}: {nu}")
        require(sp.limit(nu, k, 0) == -1, "nu = -1 at kappa = 0")
        out.append(str(want))
    return "; ".join(out)


@check("s1_single_direction", "after (1.2): for one direction B_f(Pi_n) = f D^{1/2} Pi_n D^{1/2}; it equals the simple laminate of normal n, both from the layer formula (3.2) (solid in proportion f, second phase 0) and from a layered discrete cell solved by direct minimisation; it vanishes exactly on the loads in L_n and equals fD on the loads F with DF orthogonal to L_n (d = 2, 3, void and rigid)")
def _():
    rng = np.random.default_rng(103)
    worst = 0
    for d, N in ((2, 11), (3, 5)):
        m = m_of(d)
        for phase, Lt in (("void", "J"), ("rigid", "N")):
            kappa, mu = rng.uniform(0.3, 3, 2)
            Dm = D_matrix(d, kappa, mu, phase)
            Dh = sqrtm_psd(Dm)
            for _ in range(6):
                n = unit(rng, d)
                f = rng.uniform(0.05, 0.95)
                Pn = Pi_dir(n, Dm, phase)
                B = B_f(Pn, f, Dm)
                worst = max(worst, close(B, f * Dh @ Pn @ Dh, 1e-11, "B_f(Pi_n) = f D^{1/2} Pi_n D^{1/2}"))
                Lc = orth(L_cols(n, phase))
                worst = max(worst, close(layer(Dm, np.zeros((m, m)), f, Lc), B, 1e-10, "simple laminate by (3.2)"))
                close(B @ Lc, 0, 1e-11, "loses the loads of L_n")
                require(np.linalg.matrix_rank(B, 1e-9) == m - Lc.shape[1], "vanishes only on L_n")
                # the loads F with DF orthogonal to L_n: F = D^{-1} x with x orthogonal to L_n
                x = rng.normal(size=m); x -= Lc @ (Lc.T @ x)
                F = np.linalg.solve(Dm, x)
                close(Lc.T @ (Dm @ F), 0, 1e-12, "DF orthogonal to L_n")
                close(B @ F, f * Dm @ F, 1e-11, "equals fD on the loads with DF orthogonal to L_n")
                G = rng.normal(size=m)  # and only there: F:BF < f F:DF when DF is not orthogonal to L_n
                if np.linalg.norm(Lc.T @ (Dm @ G)) > 1e-3:
                    require(G @ B @ G < f * G @ Dm @ G - 1e-12, "strictly below fD off that space")
            # a layered discrete cell: the solid is the set of grid points with (x . nu) mod N < s. For nu = e_1 and
            # nu = e_1 + e_2 every frequency of chi is a multiple of nu without aliasing, so the only normal is nu/|nu|
            Bf = range_basis(field_projector(N, d, Dm, Lt))
            pts = points(N, d)
            for nu in ([1] + [0] * (d - 1), [1, 1] + [0] * (d - 2)):
                nu = np.array(nu)
                for s in range(1, N):
                    chi = (((pts @ nu) % N) < s).astype(float)
                    TZ, _ = response_Z(chi, Bf, m)
                    f = chi.mean()
                    n = nu / np.linalg.norm(nu)
                    worst = max(worst, close(Dh @ TZ @ Dh, B_f(Pi_dir(n, Dm, phase), f, Dm), 1e-9, f"layered cell, normal {nu}, f = {f}"))
    return f"max error {worst:.1e}"


@check("s1_collar_travel", "Section 1.3, after Theorem 4: in the frame of Section 4 a collar moves further than the blocks separate by a factor of order 1/eta (sqrt2/eta in the plane, sqrt3/eta and sqrt14/eta in space, for F = I), across a gap of a thousandth of a tile in the plane and of a millionth in space (exact)")
def _():
    eta = sp.symbols("eta", positive=True)
    # the plane: face i with n = e_i, t = e_{3-i}; a collar of sign eps moves by (t - eps n)/eta relative to its block,
    # the next block moves by F e_i = e_i
    n, t = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    factors = []
    for eps in (1, -1):
        ratio = sp.simplify(((t - eps * n) / eta).norm() / n.norm())
        require(sp.simplify(ratio - sp.sqrt(2) / eta) == 0, f"plane: collar displacement / block separation = {ratio}")
        factors.append(sp.simplify(ratio * eta))
    Nn = sp.symbols("N", positive=True, integer=True)

    def gap_over_tile(gamma0):  # h = 1/(N + gamma_0) is the side of a tile and L = N h; the gap is 1 - L
        h = 1 / (Nn + gamma0)
        return sp.simplify((1 - Nn * h) / h)
    require(gap_over_tile(sp.Rational(1, 1000)) == sp.Rational(1, 1000), "plane: gap of a thousandth of a tile")  # Section 4.2
    # space: the frame a moves by w_a/eta relative to the block, the next block by e_i
    for w, c in ((sp.Matrix([1, 1, 1]), sp.sqrt(3)), (sp.Matrix([1, 2, 3]), sp.sqrt(14))):
        ratio = sp.simplify((w / eta).norm())
        require(sp.simplify(ratio - c / eta) == 0, f"space: frame displacement / block separation = {ratio}")
        factors.append(c)
    require(gap_over_tile(sp.Rational(1, 10 ** 6)) == sp.Rational(1, 10 ** 6), "space: gap of a millionth of a tile")  # Section 4.4
    require(all(1 <= float(c) <= 4 for c in factors), "the factor is of order 1/eta")
    return "sqrt2/eta, sqrt3/eta, sqrt14/eta; h/1000 and h/10^6"
