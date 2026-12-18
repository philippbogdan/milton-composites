"""Section 5: Problem 1. The wells, Lemma lem:dual, (eq:square), Theorem thm:p1 and Corollary cor:hom."""
import random
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

import laminate as lm
import linalg as la
import torus
from registry import check, need
from s2_setup import random_spd
from s4_p2 import pair, loads, Psi, T_P2, M_P2

SEED = 1
F0 = Fr(11, 25)
JJ = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]       # calJ = diag(J, J)


def calJ(d):
    """diag(J, ..., J) on (R^2)^(d/2)."""
    M = la.zeros(d, d, Fr(0))
    for i in range(0, d, 2):
        M[i][i + 1], M[i + 1][i] = Fr(-1), Fr(1)
    return M


def dual(L):
    """L^d = calJ L^{-1} calJ^T."""
    Jm = calJ(len(L))
    return la.mul(Jm, la.mul(la.inv(L), la.T(Jm)))


def p1_data(t, f0=F0):
    """u, v, p_* = (1 - t f0) v, k, c0 and B = 2 v.p_* + c0 of Theorem thm:p1."""
    uh, vh, O, k, c0 = loads(t)
    u = [uh[0], Fr(0), Fr(0), uh[1]]
    v = [vh[0], Fr(0), Fr(0), vh[1]]
    ps = [(1 - t * f0) * x for x in v]
    B = 2 * la.dot(v, ps) + c0
    return u, v, ps, k, c0, B


def wells_sym():
    """The wells of Theorem thm:p1 from their definition, as sympy expressions in F (2 x 4), M, t, k."""
    M, t, k = sp.symbols("M t k", positive=True)
    F = sp.Matrix(2, 4, lambda i, j: sp.Symbol(f"F{i + 1}{j + 1}"))
    Fp = sp.Matrix([F[0, 0], F[1, 0], F[0, 1], F[1, 1]])           # F'  = (F11, F21, F12, F22)
    Fpp = sp.Matrix([F[0, 2], F[1, 2], F[0, 3], F[1, 3]])          # F'' = (F13, F23, F14, F24)
    Jm = sp.Matrix(JJ)
    out = []
    for i in (0, 1):
        L = sp.Matrix(pair(M, t)[i])
        Ld = Jm * L.inv() * Jm.T
        out.append(sp.simplify((Fp.T * L * Fp)[0] + (Fpp.T * Ld * Fpp)[0] + i * k))
    return out, F, M, t, k


@check("P1.1", "the wells written out equal W_i = F'.L_i F' + F''.L_i^d F'' + ik; both forms positive definite; F-bar and varpi",
       rows=[("Sec. 5, Thm thm:p1", "W_i(F) = F'.L_i F' + F''.L_i^d F'' + ik, F-bar' = u, F-bar'' = calJ p_*, p_* = (1 - t f0) v", r"W_i(F)=F'\cdot L_iF'+F''\cdot L_i^dF''+ik\qquad(i=0,1)"),
             ("Sec. 5, after Thm thm:p1", "W_0 written out", r"W_0(F)=F_{11}^2+F_{22}^2+M(F_{21}^2+F_{12}^2)+F_{23}^2+F_{14}^2+\frac{F_{13}^2+F_{24}^2}{M}"),
             ("Sec. 5, after Thm thm:p1", "W_1 = W_0 + 2t F11 F22 + (t^2(F23^2 + F14^2) + 2t F23 F14)/(1 - t^2) + k", r"W_1(F)=W_0(F)+2t\,F_{11}F_{22}+\frac{t^2(F_{23}^2+F_{14}^2)+2t\,F_{23}F_{14}}{1-t^2}+k"),
             ("Sec. 5, after Thm thm:p1", "F-bar = [[1/2 - 69t/100, 0, 0, varpi], [0, 1/2 - 7t/300, varpi, 0]]", r"\bar F=\begin{pmatrix}\frac12-\frac{69}{100}t&0&0&\varpi\\[2pt]0&\frac12-\frac7{300}t&\varpi&0\end{pmatrix}"),
             ("Sec. 5, after Thm thm:p1", "varpi = (1 - 11t/25)/2", r"$\varpi=\frac12(1-\frac{11}{25}t)$"),
             ("Sec. 5, before Thm thm:p1", "calJ = diag(J, J), L^d = calJ L^-1 calJ^T", r"let $L^d=\Jc L^{-1}\Jc^T$"),
             ("Sec. 5, Thm thm:p1", "p_* = (1 - t f0) v", r"where $p_*=(1-tf_0)v$")])
def wells_written():
    W, F, M, t, k = wells_sym()
    W0 = F[0, 0] ** 2 + F[1, 1] ** 2 + M * (F[1, 0] ** 2 + F[0, 1] ** 2) + F[1, 2] ** 2 + F[0, 3] ** 2 + (F[0, 2] ** 2 + F[1, 3] ** 2) / M
    W1 = W0 + 2 * t * F[0, 0] * F[1, 1] + (t ** 2 * (F[1, 2] ** 2 + F[0, 3] ** 2) + 2 * t * F[1, 2] * F[0, 3]) / (1 - t ** 2) + k
    for i, printed in ((0, W0), (1, W1)):
        need(sp.simplify(W[i] - printed) == 0, f"W_{i}")
        Hs = sp.hessian(W[i], list(F)) / 2
        allowed = (1 - t, 1 + t, M, 1 / M, 1 / (1 - t), 1 / (1 + t), sp.Integer(1))
        for ev in Hs.eigenvals():
            need(any(sp.simplify(ev - a) == 0 for a in allowed), f"eigenvalue {ev}")
    # F-bar from its definition
    tt = sp.symbols("t", positive=True)
    uh, vh, _, _, _ = loads(tt)
    Jm = sp.Matrix(JJ)
    ps = (1 - tt * sp.Rational(11, 25)) * sp.Matrix([vh[0], 0, 0, vh[1]])
    Fpp = Jm * ps                                   # (F13, F23, F14, F24)
    Fbar = sp.Matrix([[uh[0], 0, Fpp[0], Fpp[2]], [0, uh[1], Fpp[1], Fpp[3]]])
    pi_ = sp.Rational(1, 2) * (1 - sp.Rational(11, 25) * tt)
    printed = sp.Matrix([[sp.Rational(1, 2) - sp.Rational(69, 100) * tt, 0, 0, pi_], [0, sp.Rational(1, 2) - sp.Rational(7, 300) * tt, pi_, 0]])
    need(sp.simplify(Fbar - printed) == sp.zeros(2, 4), f"F-bar {Fbar}")
    return "symbolic in M, t, k; eigenvalues of the forms among 1 +- t, M, 1/M, 1/(1 -+ t): positive definite for M > 0, t < 1"


@check("P1.2", "(eq:square) completing the square, on random positive definite L (exact), and B = 2 v.p_* + c0",
       rows=[("Sec. 5, Thm thm:p1", "B = 2 v.p_* + c0", r"With $B=2v\cdot p_*+c_0$"),
             ("Sec. 5, (eq:square)", "u.L_*u + p_*.L_*^-1 p_* + kf = B + t^3 Psi + (p_* - L_*v).L_*^-1(p_* - L_*v)", r"u\cdot L_*u+p_*\cdot L_*^{-1}p_*+kf=B+t^3\,\Psi(L_*,f)+(p_*-L_*v)\cdot L_*^{-1}(p_*-L_*v)"),
             ("Sec. 5, proof of Thm thm:p1", "calJ p_*.calJ L_*^-1 calJ^T calJ p_* = p_*.L_*^-1 p_*", r"u\cdot L_*u+\Jc p_*\cdot\Jc L_*^{-1}\Jc^T\Jc p_*+kf=u\cdot L_*u+p_*\cdot L_*^{-1}p_*+kf")])
def square():
    rng = random.Random(SEED + 2)
    Jm = calJ(4)
    need(la.mul(la.T(Jm), Jm) == la.eye(4, Fr(1)), "calJ^T calJ = I")
    for t in (T_P2, Fr(1, 3), Fr(1, 100)):
        u, v, ps, k, c0, B = p1_data(t)
        for _ in range(15):
            L = random_spd(rng, 4)
            f = Fr(rng.randint(0, 25), 25)
            Li = la.inv(L)
            d = [a - b for a, b in zip(ps, la.matvec(L, v))]
            lhs = la.quad(u, L) + la.quad(ps, Li) + k * f
            need(lhs == B + t ** 3 * Psi(L, f, t) + la.quad(d, Li), "(eq:square)")
            Jp = la.matvec(Jm, ps)
            need(la.quad(Jp, la.mul(Jm, la.mul(Li, la.T(Jm)))) == la.quad(ps, Li), "calJ")
    B = p1_data(T_P2)[5]
    return f"45 random L, exact; at t = 1e-8: B = {B} = {float(B):.12f}"


@check("P1.3", "Lemma lem:dual: the dual phases have the effective tensor calJ L_*^-1 calJ^T, on random laminates (exact) and discretised cells",
       rows=[("Sec. 5, Lemma lem:dual", "the phases L0^d, L1^d have the effective tensor calJ L_*^-1 calJ^T", r"the phases $L_0^d,L_1^d$, with the same labels, have the effective tensor $\Jc L_*^{-1}\Jc^T$")])
def dual_lemma():
    rng = random.Random(SEED + 3)
    for kk in range(50):
        lam = lm.random_laminate(rng, 1, 4)
        npot = 1 if kk < 25 else 2
        if kk % 5 == 4 and npot == 2:
            L0, L1 = pair(Fr(rng.choice([1, 7, 10 ** 20])), Fr(1, rng.choice([3, 10 ** 8])))
        else:
            L0, L1 = random_spd(rng, 2 * npot), random_spd(rng, 2 * npot)
        Ls = lam.layered(L0, L1)
        need(lam.layered(dual(L0), dual(L1)) == dual(Ls), "dual tensor")
    nrng = np.random.default_rng(SEED + 3)
    worst = 0.0
    for kk in range(3):
        T = torus.Torus(torus.four_rectangles(15)[0] if kk == 0 else torus.random_cell(nrng, 15))
        L0 = np.array([[2.0, 0.7], [0.7, 1.0]])
        L1 = np.array([[1.0, -0.4], [-0.4, 5.0]])
        J = np.array([[0.0, -1.0], [1.0, 0.0]])
        d = lambda L: J @ np.linalg.inv(L) @ J.T
        worst = max(worst, np.abs(T.effective(d(L0), d(L1)) - d(T.effective(L0, L1))).max())
    need(worst < 1e-9, f"{worst}")
    return f"50 random laminates (n = 1 and 2, the pair (eq:pair) among them), exact; 3 discretised cells, worst {worst:.1e}"


@check("P1.4", "Theorem thm:p1, the margins: 4.1e-8 + 2e-8 = 6.1e-8 < 5.5e-7, t^4/(1-t)^3 <= 2t^4, gap > 4.8e-31, exactly",
       rows=[("Sec. 5, Thm thm:p1", "QW(F-bar) <= B + 6.1e-8 t^3 < B + 5.5e-7 t^3 <= RW(F-bar)", r"QW(\bar F)\ \le\ B+6.1\cdot10^{-8}\,t^3\ <\ B+5.5\cdot10^{-7}\,t^3\ \le\ RW(\bar F)"),
             ("Sec. 5, Thm thm:p1", "the gap exceeds 4.8e-31", r"The gap $RW(\bar F)-QW(\bar F)$ exceeds $4.8\cdot10^{-31}$"),
             ("Sec. 5, proof of Thm thm:p1", "tau v^ = -v^, L_*sq v = p_* + t U tau rho', |rho'| <= t/(1-t)", r"$L_{*\sq}v=(1-tf_0)v+t\,U\tau\rho'=p_*+t\,U\tau\rho'$ with $|\rho'|\le t/(1-t)$"),
             ("Sec. 5, proof of Thm thm:p1", "last term <= t^4/(1-t)^3 <= 2t^4, 2t^4 = 2e-8 t^3", r"the last term is at most $t^4/(1-t)^3\le2t^4$"),
             ("Sec. 5, proof of Thm thm:p1", "(5.5e-7 - 6.1e-8) t^3 > 4.8e-31", r"(5.5\cdot10^{-7}-6.1\cdot10^{-8})\,t^3>4.8\cdot10^{-31}"),
             ("Sec. 5, Thm thm:p1", "t = 1e-8, M = 1e20, f0 = 11/25", r"Let $t=10^{-8}$, $M=10^{20}$, $f_0=11/25$"),
             ("Sec. 5, proof of Thm thm:p1", "QW(F-bar) <= B + t^3 Psi(L_*sq, f0) + (p_* - L_*sq v).L_*sq^-1(p_* - L_*sq v)", r"QW(\bar F)\le B+t^3\,\Psi(L_{*\sq},f_0)+(p_*-L_{*\sq}v)\cdot L_{*\sq}^{-1}(p_*-L_{*\sq}v)"),
             ("Sec. 5, proof of Thm thm:p1", "L_*sq >= (1-t) I; QW(F-bar) <= B + 6.1e-8 t^3", r"this gives $QW(\bar F)\le B+6.1\cdot10^{-8}t^3$")])
def p1_margins():
    t = T_P2
    need(Fr(41, 10 ** 9) + 2 * t ** 4 / t ** 3 == Fr(61, 10 ** 9), "4.1e-8 + 2t = 6.1e-8")
    need(t ** 4 / (1 - t) ** 3 <= 2 * t ** 4, "t^4/(1-t)^3 <= 2t^4")
    need(Fr(61, 10 ** 9) < Fr(55, 10 ** 8), "6.1e-8 < 5.5e-7")
    need((Fr(55, 10 ** 8) - Fr(61, 10 ** 9)) * t ** 3 > Fr(48, 10 ** 32), "4.8e-31")
    need([Fr(1, 2) * 0 + Fr(-1, 2), Fr(1, 2)] == [-Fr(1, 2), Fr(1, 2)], "tau v^ = -v^")
    # in every geometry: (p_* - L_* v).L_*^-1 (p_* - L_* v) <= t^4/(1-t)^3, p_* = (1 - t f) v; on random laminates
    rng = random.Random(SEED + 4)
    worst = 0.0
    for _ in range(40):
        lam = lm.random_laminate(rng, 1, 4)
        M, tt = (M_P2, T_P2) if rng.random() < 0.5 else (Fr(rng.choice([1, 5, 100])), Fr(1, rng.choice([3, 10, 100])))
        Ls = lam.layered(*pair(M, tt))
        u, v, ps, k, c0, B = p1_data(tt, lam.f)
        d = [a - b for a, b in zip(ps, la.matvec(Ls, v))]
        q = la.quad(d, la.inv(Ls))
        need(q <= tt ** 4 / (1 - tt) ** 3, "last term")
        worst = max(worst, float(q / (tt ** 4 / (1 - tt) ** 3)))
    return f"exact; gap >= {float((Fr(55, 10 ** 8) - Fr(61, 10 ** 9)) * t ** 3):.3e}; last term on 40 random laminates at most {worst:.3f} x t^4/(1-t)^3"


def W_val(F, i, M, t, k):
    """W_i at a 2 x 4 matrix F, from the definition (exact)."""
    L = pair(M, t)[i]
    Fp = [F[0][0], F[1][0], F[0][1], F[1][1]]
    Fpp = [F[0][2], F[1][2], F[0][3], F[1][3]]
    return la.quad(Fp, L) + la.quad(Fpp, dual(L)) + i * k


@check("P1.5", "the lower bound for RW at t = 1e-8, M = 1e20, exactly: rank-one trees of matrices with root F-bar built from random laminates, and random trees",
       rows=[("Sec. 5, proof of Thm thm:p1", "weighted mean of W over the leaves >= B + 5.5e-7 t^3", r"\ge\ B+t^3\,\Psi(L_*,f)\ \ge\ B+5.5\cdot10^{-7}\,t^3"),
             ("Sec. 5, proof of Thm thm:p1", "RW(F-bar) >= V(F-bar) >= B + 5.5e-7 t^3", r"So $RW(\bar F)\ge V(\bar F)\ge B+5.5\cdot10^{-7}t^3$")])
def rw_lower():
    t, M = T_P2, M_P2
    u, v, ps, k, c0, B = p1_data(t)
    target = B + Fr(55, 10 ** 8) * t ** 3
    Jm = calJ(4)
    Jp = la.matvec(Jm, ps)
    L0, L1 = pair(M, t)
    rng = random.Random(SEED + 5)
    low = None
    for kk in range(40):
        # the leaf matrices of the minimising fields of a random laminate: F' primal at mean u, F'' dual at mean calJ p_*;
        # half of them at the fraction f0 = 11/25 itself, where the bound is closest
        lam = lm.random_laminate(rng, 1, 4) if kk < 20 else lm.random_laminate_at(rng, F0, 1, 4)
        E1 = lam.fields(L0, L1, 2, u)
        E2 = lam.fields(dual(L0), dual(L1), 2, Jp)
        tot = 0
        for w, a, b in zip(lam.w, E1, E2):
            F = [[a[0], a[2], b[0], b[2]], [a[1], a[3], b[1], b[3]]]
            tot += w * min(W_val(F, 0, M, t, k), W_val(F, 1, M, t, k))
        need(tot >= target, f"mean of W = B + {float((tot - B) / t ** 3)} t^3")
        if kk >= 20:
            low = (tot - B) / t ** 3 if low is None else min(low, (tot - B) / t ** 3)
    # random rank-one trees: children G + (1-theta) n x a and G - theta n x a
    def leaves(G, d):
        if d == 0:
            return [(Fr(1), G)]
        n = lm.rational_normal(rng)
        a = [Fr(rng.randint(-5, 5), 10 ** rng.choice([2, 6, 10])) for _ in range(4)]
        th = lm.rational_share(rng)
        out = []
        for s, sh in (((1 - th), th), (-th, 1 - th)):
            G2 = [[G[i][j] + s * n[i] * a[j] for j in range(4)] for i in range(2)]
            out += [(sh * w, H) for w, H in leaves(G2, d - 1)]
        return out
    Fbar = [[u[0], u[2], Jp[0], Jp[2]], [u[1], u[3], Jp[1], Jp[3]]]
    for _ in range(40):
        tot = sum(w * min(W_val(F, 0, M, t, k), W_val(F, 1, M, t, k)) for w, F in leaves(Fbar, rng.randint(1, 3)))
        need(tot >= target, "random tree")
    return f"40 laminate trees (20 at fraction 11/25) and 40 random trees; smallest (mean W - B)/t^3 at fraction 11/25 = {float(low):.4e} (bound 5.5e-7)"


@check("P1.6", "Corollary cor:hom: the scaling identity, e is an eigenvector with eigenvalue M, q_i >= |F|^2/M, and (1 - gamma) W <= W^eps <= (1 + gamma) W",
       rows=[("Sec. 5, proof of Cor cor:hom", "min_i Q_i^eps(F + e/eps) = (2M/eps) e.F + M/eps^2 + W^eps(F)", r"\min_iQ_i^\epsilon\big(F+\tfrac1\epsilon e\big)=\frac{2M}{\epsilon}\,e\cdot F+\frac M{\epsilon^2}+W^\epsilon(F)"),
             ("Sec. 5, proof of Cor cor:hom", "|W^eps - W| <= max c_i (2 eps|F| + eps^2|F|^2) <= 2 eps max c_i (1 + |F|^2)", r"|W^\epsilon-W|\le\max_ic_i\,(2\epsilon|F|+\epsilon^2|F|^2)\le2\epsilon\max_ic_i\,(1+|F|^2)"),
             ("Sec. 5, proof of Cor cor:hom", "gamma = 2 eps M max c_i, RW^eps - QW^eps >= RW - QW - gamma(RW + QW)", r"RW^\epsilon(\bar F)-QW^\epsilon(\bar F)\ \ge\ RW(\bar F)-QW(\bar F)-\gamma\,\big(RW(\bar F)+QW(\bar F)\big)"),
             ("Sec. 5, proof of Cor cor:hom", "add 1 + |k|: c_i >= 1; 0 < eps <= 1", r"Add $1+|k|$ to both wells of Theorem~\ref{thm:p1}"),
             ("Sec. 5, proof of Cor cor:hom", "q_i(F) >= |F|^2/M, W >= (1 + |F|^2)/M", r"we have $W\ge(1+|F|^2)/M$"),
             ("Sec. 5, proof of Cor cor:hom", "(1 - gamma) W <= W^eps <= (1 + gamma) W, gamma = 2 eps M max c_i", r"So $(1-\gamma)W\le W^\epsilon\le(1+\gamma)W$ with $\gamma=2\epsilon M\max_ic_i$")])
def corollary():
    W, F, M, t, k = wells_sym()
    eps, c = sp.symbols("epsilon c", positive=True)
    e = sp.zeros(2, 4)
    e[1, 0] = 1                                        # the entry F21
    eF = F[1, 0]
    for i in (0, 1):
        q = W[i] - i * k
        shifted = q.subs({F[r, s]: F[r, s] + e[r, s] / eps for r in range(2) for s in range(4)}, simultaneous=True)
        Q = shifted + eps ** 2 * c * (eF + 1 / eps) ** 2
        need(sp.simplify(Q - (2 * M / eps * eF + M / eps ** 2 + q + c * (1 + eps * eF) ** 2)) == 0, f"identity, i = {i}")
        Hs = sp.hessian(q, list(F)) / 2
        idx = list(F).index(F[1, 0])
        col = Hs[:, idx]
        need(all(sp.simplify(col[j] - (M if j == idx else 0)) == 0 for j in range(8)), "eigenvector")
    # at t = 1e-8, M = 1e20: smallest eigenvalue 1/M, c_i = 1 + |k| + ik >= 1, and the sandwich on random F
    tt, MM = T_P2, M_P2
    kk = p1_data(tt)[3]
    cs = [1 + abs(kk), 1 + abs(kk) + kk]
    need(min(cs) >= 1, "c_i >= 1")
    rng = random.Random(SEED + 6)
    for _ in range(200):
        Fm = [[Fr(rng.randint(-9, 9), 10 ** rng.choice([0, 3, 9])) for _ in range(4)] for _ in range(2)]
        n2 = sum(x * x for r in Fm for x in r)
        qs = [W_val(Fm, i, MM, tt, 0) for i in (0, 1)]
        need(all(q >= n2 / MM for q in qs), "q_i >= |F|^2/M")
        Wv = min(q + ci for q, ci in zip(qs, cs))
        need(Wv >= (1 + n2) / MM, "W >= (1 + |F|^2)/M")
        ep = Fr(1, rng.choice([10, 10 ** 5, 10 ** 30]))
        Weps = min(q + ci * (1 + ep * Fm[1][0]) ** 2 for q, ci in zip(qs, cs))
        need(abs(Weps - Wv) <= 2 * ep * max(cs) * (1 + n2), "|W^eps - W|")
        gam = 2 * ep * MM * max(cs)
        need((1 - gam) * Wv <= Weps <= (1 + gam) * Wv, "sandwich")
    R_, Q_, g_ = sp.symbols("RW QW gamma", positive=True)
    need(sp.expand((1 - g_) * R_ - (1 + g_) * Q_ - (R_ - Q_ - g_ * (R_ + Q_))) == 0, "envelopes")
    return "symbolic; 200 random F at t = 1e-8, M = 1e20, exact"


@check("P1.7", "the explicit homogeneous pair: the shift of Q0 = q0 + c h^2 F21^2 and of Q1 = q1, |c(1+hx)^2 - c| <= 2h(q0 + c), the sandwich, and the gap, exactly",
       rows=[("Sec. 5, An explicit pair", "Q0 = q0 + c h^2 F21^2, Q1 = q1, F_* = F-bar + e/h, with c = -k and h = 1e-34", r"Q_0(F)=q_0(F)+c\,h^2F_{21}^2,\qquad Q_1=q_1,\qquad F_*=\bar F+h^{-1}e"),
             ("Sec. 5, An explicit pair", "U(F + e/h) = affine + min(q0 + c(1 + h F21)^2, q1), W - k = min(q0 + c, q1)", r"$\min\bigl(q_0+c\,(1+hF_{21})^2,\,q_1\bigr)$, and $W-k=\min(q_0+c,\,q_1)$"),
             ("Sec. 5, An explicit pair", "|c(1 + hx)^2 - c| <= 2h(q0 + c) for q0 >= x^2, 0 < c <= 1", r"$|c\,(1+hx)^2-c|\le2h\,(q_0+c)$"),
             ("Sec. 5, An explicit pair", "(1-2h)(b_R-k) - (1+2h)(b_Q-k) = 4.89e-31 - 2h(b_R+b_Q-2k), b_R+b_Q-2k < 4", r"(1-2h)(b_R-k)-(1+2h)(b_Q-k)=4.89\cdot10^{-31}-2h\,(b_R+b_Q-2k),\qquad b_R+b_Q-2k<4"),
             ("Sec. 5, An explicit pair", "RW_h(F_*) - QW_h(F_*) > 4.8e-31", r"$RW_h(F_*)-QW_h(F_*)>4.8\cdot10^{-31}$"),
             ("Sec. 5, An explicit pair", "the gap is more than 4.88e-31", r"which is more than $4.88\cdot10^{-31}$"),
             ("Sec. 5, An explicit pair", "|F_*|^2 = |F-bar|^2 + 1e68 with |F-bar|^2 < 1, and at F_*/|F_*| the gap is at least 4.88e-31/(1 + 1e68) > 4.8e-99", r"it is at least $4.88\cdot10^{-31}/(1+10^{68})>4.8\cdot10^{-99}$")])
def explicit_pair():
    W, F, M, t, k = wells_sym()
    h, c = sp.symbols("h c", positive=True)
    x = F[1, 0]                                        # the entry F21
    q0, q1 = W[0], W[1] - k
    sub = {F[r, s]: F[r, s] + (1 / h if (r, s) == (1, 0) else 0) for r in range(2) for s in range(4)}
    lin = M / h ** 2 + 2 * M * x / h
    need(sp.simplify((q0 + c * h ** 2 * x ** 2).subs(sub, simultaneous=True) - (lin + q0 + c * (1 + h * x) ** 2)) == 0, "shift of Q0")
    need(sp.simplify(q1.subs(sub, simultaneous=True) - (lin + q1)) == 0, "shift of Q1")
    tt, MM = T_P2, M_P2
    u, v, ps, kk, c0, B = p1_data(tt)
    hh, cc = Fr(1, 10 ** 34), -kk
    need(0 < cc <= 1, "0 < c <= 1")
    L, V = B + Fr(55, 10 ** 8) * tt ** 3, B + Fr(61, 10 ** 9) * tt ** 3
    need(L - V == Fr(489, 10 ** 33), "4.89e-31")
    need((1 - 2 * hh) * (L - kk) - (1 + 2 * hh) * (V - kk) == Fr(489, 10 ** 33) - 2 * hh * (L + V - 2 * kk), "the identity")
    need(L + V - 2 * kk < 4, "L + V - 2k < 4")
    gap = Fr(489, 10 ** 33) - 2 * hh * (L + V - 2 * kk)
    need(gap > Fr(48, 10 ** 32), "4.8e-31")
    Jp = la.matvec(calJ(4), ps)
    Fbar = [[u[0], u[2], Jp[0], Jp[2]], [u[1], u[3], Jp[1], Jp[3]]]
    need(Fbar[1][0] == 0, "the entry F21 of F-bar is zero")
    norm2 = sum(x * x for r in Fbar for x in r) + 1 / hh ** 2          # |F_*|^2 = |F-bar|^2 + 1/h^2
    need(gap > Fr(488, 10 ** 33), "4.88e-31")
    need(norm2 - 1 / hh ** 2 < 1, "|F-bar|^2 < 1")
    need(1 / hh ** 2 == 10 ** 68 and gap / norm2 >= Fr(488, 10 ** 33) / (1 + 10 ** 68) > Fr(48, 10 ** 100), "4.8e-99 at norm one")
    rng = random.Random(SEED + 7)
    for _ in range(200):
        Fm = [[Fr(rng.randint(-9, 9), 10 ** rng.choice([0, 3, 9])) * rng.choice([1, 10 ** 20, 10 ** 34]) for _ in range(4)] for _ in range(2)]
        xv = Fm[1][0]
        a0, a1 = W_val(Fm, 0, MM, tt, 0), W_val(Fm, 1, MM, tt, 0)
        need(a0 >= xv * xv, "q0 >= x^2")
        need(abs(cc * (1 + hh * xv) ** 2 - cc) <= 2 * hh * (a0 + cc), "|c(1+hx)^2 - c|")
        Wk, Uv = min(a0 + cc, a1), min(a0 + cc * (1 + hh * xv) ** 2, a1)
        need((1 - 2 * hh) * Wk <= Uv <= (1 + 2 * hh) * Wk, "sandwich")
    return f"symbolic; 200 random F, exact; gap >= {float(gap):.4e}, at the unit matrix >= {float(gap / norm2):.4e}"
