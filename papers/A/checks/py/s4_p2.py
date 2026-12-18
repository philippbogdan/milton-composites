"""Section 4: Problem 2. The pair (eq:pair), Lemmas lem:exp, lem:test, lem:cell and Theorem thm:p2."""
import random
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np
import sympy as sp

import cell
import laminate as lm
import linalg as la
import torus
from registry import check, need
from s3_p5 import Phi, BOUND

SEED = 4
T_P2, M_P2 = Fr(1, 10 ** 8), Fr(10 ** 20)        # t and M of Theorem thm:p2


def pair(M, t):
    """(eq:pair): L0 = diag(1, M, M, 1), L1 = L0 + t U tau U^T with U = (e1 e4), tau = [[0,1],[1,0]]."""
    one = M ** 0
    L0 = [[one, 0 * one, 0 * one, 0 * one], [0 * one, M, 0 * one, 0 * one], [0 * one, 0 * one, M, 0 * one], [0 * one, 0 * one, 0 * one, one]]
    L1 = [r[:] for r in L0]
    L1[0][3] += t
    L1[3][0] += t
    return L0, L1


def selectors(M):
    """(eq:sel): p(n) = n1^2/(n1^2 + M n2^2), r(n) = n2^2/(M n1^2 + n2^2)."""
    return (lambda n: n[0] ** 2 / (n[0] ** 2 + M * n[1] ** 2)), (lambda n: n[1] ** 2 / (M * n[0] ** 2 + n[1] ** 2))


def H_of(Ls):
    """H with L_* U = U H: the (1,4) block of L_*."""
    return [[Ls[0][0], Ls[0][3]], [Ls[3][0], Ls[3][3]]]


def loads(t):
    """(eq:loads) and (eq:Psi): u^, v^, O, k, c0."""
    uh = [Fr(1, 2) - Fr(69, 100) * t, Fr(1, 2) - Fr(7, 300) * t]
    vh = [Fr(1, 2), Fr(-1, 2)]
    O = [[uh[i] * uh[j] - vh[i] * vh[j] for j in range(2)] for i in range(2)]
    k = 9 * t ** 3 / 2500 - 2 * t * O[0][1]
    c0 = O[0][0] + O[1][1] - 9 * t ** 3 / 7500
    return uh, vh, O, k, c0


def Psi(Ls, f, t):
    """(eq:Psi): Psi = (u.L_* u - v.L_* v + k f - c0)/t^3, u = U u^, v = U v^."""
    uh, vh, O, k, c0 = loads(t)
    u = [uh[0], 0, 0, uh[1]]
    v = [vh[0], 0, 0, vh[1]]
    return (la.quad(u, Ls) - la.quad(v, Ls) + k * f - c0) / t ** 3


def moments(lam, M):
    p, r = selectors(M)
    return lam.mu(p), lam.mu(r), lam.K(p, r)


@check("P2.1", "the pair (eq:pair): L0, L1, the coupling 2t d1u1 d2u2, L1 >= (1-t) I for M >= 1; t = 1e-8, M = 1e20",
       rows=[("Sec. 4, (eq:pair)", "U = (e1 e4), tau = [[0,1],[1,0]], L0 = diag(1,M,M,1), L1 = L0 + t U tau U^T", r"U=(e_1\ e_4),\qquad \tau=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad L_0=\diag(1,M,M,1),\qquad L_1=L_0+t\,U\tau U^T"),
             ("Sec. 4, after (eq:pair)", "the phases differ by 2t d1u1 d2u2; L1 >= (1-t) I for M >= 1", r"$L_1\succeq(1-t)I$ for $M\ge1$"),
             ("Sec. 4, Thm thm:p2", "N = 2, t = 10^-8, M = 10^20", r"Let $N=2$, $t=10^{-8}$ and $M=10^{20}$"),
             ("Sec. 4, after (eq:pair)", "the coupling 2t d1u1 d2u2", r"The two phases differ only by the coupling $2t\,\partial_1u_1\,\partial_2u_2$")])
def the_pair():
    M, t = sp.symbols("M t", positive=True)
    E = sp.Matrix(sp.symbols("E1:5"))
    U = sp.Matrix([[1, 0], [0, 0], [0, 0], [0, 1]])
    tau = sp.Matrix([[0, 1], [1, 0]])
    L0 = sp.diag(1, M, M, 1)
    L1 = L0 + t * U * tau * U.T
    need(L1 == sp.Matrix(pair(M, t)[1]), "pair()")
    need(sp.expand((E.T * (L1 - L0) * E)[0] - 2 * t * E[0] * E[3]) == 0, "coupling")
    ev = L1.eigenvals()
    need(set(ev) == {1 - t, 1 + t, M}, f"{ev}")
    need(T_P2 == Fr(1, 10 ** 8) and M_P2 == 10 ** 20, "values")
    return "eigenvalues 1 - t, 1 + t, M (twice): L1 >= (1-t) I when M >= 1 > 1 - t"


@check("P2.2", "the selectors (eq:sel): 0 <= p <= n1^2, 0 <= r <= n2^2, p + r <= 1 for M >= 1",
       rows=[("Sec. 4, (eq:sel)", "p = n1^2/(n1^2 + M n2^2), r = n2^2/(M n1^2 + n2^2)", r"p(n)=\frac{n_1^2}{n_1^2+Mn_2^2},\qquad r(n)=\frac{n_2^2}{Mn_1^2+n_2^2}"),
             ("Sec. 4, after (eq:sel)", "0 <= p <= n1^2, 0 <= r <= n2^2, p + r <= 1", r"$0\le p\le n_1^2$ and $0\le r\le n_2^2$, so $p+r\le1$")])
def the_selectors():
    a, M = sp.symbols("a M", positive=True)           # a = n1^2, n2^2 = 1 - a
    p = a / (a + M * (1 - a))
    need(sp.factor(a - p) == sp.factor(a * (1 - a) * (M - 1) / (a + M * (1 - a))), "n1^2 - p = n1^2 n2^2 (M-1)/(...) >= 0")
    rng = random.Random(SEED + 2)
    for _ in range(500):
        n = lm.rational_normal(rng)
        M_ = Fr(rng.randint(1, 1000), rng.randint(1, 3)) + 1
        ps, rs = selectors(M_)
        need(0 <= ps(n) <= n[0] ** 2 and 0 <= rs(n) <= n[1] ** 2 and ps(n) + rs(n) <= 1, "bounds")
    return "symbolic; 500 random rational directions and M"


@check("P2.3", "Lemma lem:exp (eq:H) on random laminates, exactly: L_* U a = U H a, ||D|| <= t^4/(1-t), and |rho'| <= t|a|/(1-t)",
       rows=[("Sec. 4, Lemma lem:exp, (eq:H)", "L_* U a = U H a, H = I + tf tau - t^2 diag(mu(r), mu(p)) + t^3 K(p,r) tau + D, ||D|| <= t^4/(1-t)", r"H=I+tf\,\tau-t^2\diag\big(\mu(r),\mu(p)\big)+t^3K(p,r)\,\tau+D,\qquad\|D\|\le\frac{t^4}{1-t}"),
             ("Sec. 4, Lemma lem:exp", "H a = a + tf tau a + t tau rho', |rho'| <= t|a|/(1-t)", r"Moreover $Ha=a+tf\,\tau a+t\,\tau\rho'$ with $|\rho'|\le t|a|/(1-t)$"),
             ("Sec. 4, proof of Lemma lem:exp", "tau diag(mu(p), mu(r)) tau = diag(mu(r), mu(p)); rest <= t^3|a|/(1-t)", r"Since $\tau\,\diag(\mu(p),\mu(r))\,\tau=\diag(\mu(r),\mu(p))$"),
             ("Sec. 4, proof of Lemma lem:exp", "the rest is at most sum_{i>=3} t^i |a| = t^3|a|/(1-t)", r"\sum_{i\ge3}t^i|a|=t^3|a|/(1-t)")])
def exp_laminates():
    a, b = sp.symbols("a b")
    tau = sp.Matrix([[0, 1], [1, 0]])
    need(tau * sp.diag(a, b) * tau == sp.diag(b, a), "tau diag tau")
    rng = random.Random(SEED + 3)
    worstD = worstR = 0.0
    for _ in range(60):
        lam = lm.random_laminate(rng, 1, 4)
        M = Fr(rng.choice([1, 2, 5, 30, 1000]))
        t = Fr(1, rng.choice([2, 3, 5, 10, 100])) * Fr(rng.randint(1, 9), 9)
        L0, L1 = pair(M, t)
        Ls = lam.layered(L0, L1)
        need(all(Ls[i][j] == 0 for i in (1, 2) for j in (0, 3)), "L_* U a is not in the range of U")
        H = H_of(Ls)
        mp_, mr, K = moments(lam, M)
        f = lam.f
        model = [[1 - t ** 2 * mr, t * f + t ** 3 * K], [t * f + t ** 3 * K, 1 - t ** 2 * mp_]]
        D = la.sub(H, model)
        need(la.norm_le_sym2(D, t ** 4 / (1 - t)), "||D|| > t^4/(1-t)")
        R1 = la.sub(H, [[1, t * f], [t * f, 1]])                 # t tau rho' = (H - I - tf tau) a
        need(la.norm_le_sym2(R1, t ** 2 / (1 - t)), "|rho'| > t|a|/(1-t)")
        worstD = max(worstD, float(la.maxabs(D) / (t ** 4 / (1 - t))))
        worstR = max(worstR, float(la.maxabs(R1) / (t ** 2 / (1 - t))))
    return f"60 random laminates, M in [1, 1000], t in (0, 1); largest entry of D over t^4/(1-t): {worstD:.3f}; of t tau rho' over t^2/(1-t): {worstR:.3f}"


@check("P2.4", "the loads (eq:loads), (eq:Psi): the entries of O, k, c0, and the expansion of Psi in the proof of Lemma lem:test",
       rows=[("Sec. 4, (eq:loads)", "u^ = (1/2 - 69t/100, 1/2 - 7t/300), v^ = (1/2, -1/2), O = u^u^T - v^v^T", r"\hat u=\begin{pmatrix}\frac12-\frac{69}{100}t\\[2pt]\frac12-\frac7{300}t\end{pmatrix},\quad\hat v=\begin{pmatrix}\frac12\\[2pt]-\frac12\end{pmatrix}"),
             ("Sec. 4, (eq:Psi)", "k = 9t^3/2500 - 2t O12, c0 = tr O - 9t^3/7500", r"k=\frac{9t^3}{2500}-2tO_{12},\qquad c_0=\tr O-\frac{9t^3}{7500}"),
             ("Sec. 4, proof of Lemma lem:test", "O11 = -69t/100 + (69t/100)^2", r"O_{11}=-\tfrac{69}{100}t+\big(\tfrac{69}{100}t\big)^2"),
             ("Sec. 4, proof of Lemma lem:test", "O22 = -7t/300 + (7t/300)^2", r"O_{22}=-\tfrac7{300}t+\big(\tfrac7{300}t\big)^2"),
             ("Sec. 4, proof of Lemma lem:test", "O12 = 1/2 - 107t/300 + 161t^2/10000", r"O_{12}=\tfrac12-\tfrac{107}{300}t+\tfrac{161}{10000}t^2"),
             ("Sec. 4, proof of Lemma lem:test", "Psi = 3/2500 + 9f/2500 + 7mu(p)/300 + 69mu(r)/100 + 2 O12 K - t[(69/100)^2 mu(r) + (7/300)^2 mu(p)] + tr(OD)/t^3", r"\Psi=\tfrac{3}{2500}+\tfrac{9}{2500}f+\tfrac{7}{300}\mu(p)+\tfrac{69}{100}\mu(r)+2O_{12}K(p,r)"),
             ("Sec. 4, proof of Lemma lem:test", "u.L_*u - v.L_*v = tr(OH)", r"$u\cdot L_*u-v\cdot L_*v=\tr(OH)$")])
def loads_algebra():
    t, f, mp_, mr, K, d1, d2, d3 = sp.symbols("t f mup mur K d1 d2 d3")
    uh, vh, O, k, c0 = loads(t)
    need(sp.expand(O[0][0] - (-sp.Rational(69, 100) * t + (sp.Rational(69, 100) * t) ** 2)) == 0, "O11")
    need(sp.expand(O[1][1] - (-sp.Rational(7, 300) * t + (sp.Rational(7, 300) * t) ** 2)) == 0, "O22")
    need(sp.expand(O[0][1] - (sp.Rational(1, 2) - sp.Rational(107, 300) * t + sp.Rational(161, 10000) * t ** 2)) == 0, "O12")
    D = sp.Matrix([[d1, d2], [d2, d3]])
    tau = sp.Matrix([[0, 1], [1, 0]])
    H = sp.eye(2) + t * f * tau - t ** 2 * sp.diag(mr, mp_) + t ** 3 * K * tau + D
    Om = sp.Matrix(O)
    # u.L u - v.L v = tr(O H) when L U = U H (u = U u^, v = U v^)
    Ls = sp.zeros(4)
    for i, I_ in enumerate((0, 3)):
        for j, J_ in enumerate((0, 3)):
            Ls[I_, J_] = H[i, j]
    u = sp.Matrix([uh[0], 0, 0, uh[1]])
    v = sp.Matrix([vh[0], 0, 0, vh[1]])
    need(sp.expand((u.T * Ls * u - v.T * Ls * v)[0] - (Om * H).trace()) == 0, "tr(OH)")
    Psi_ = sp.expand(((Om * H).trace() + k * f - c0) / t ** 3)
    printed = (sp.Rational(3, 2500) + sp.Rational(9, 2500) * f + sp.Rational(7, 300) * mp_ + sp.Rational(69, 100) * mr
               + 2 * O[0][1] * K - t * (sp.Rational(69, 100) ** 2 * mr + sp.Rational(7, 300) ** 2 * mp_) + (Om * D).trace() / t ** 3)
    need(sp.simplify(Psi_ - printed) == 0, "the expansion of Psi")
    need(sp.expand(Phi(f, mp_, mr, K) / 7500 - (sp.Rational(3, 2500) + sp.Rational(9, 2500) * f + sp.Rational(7, 300) * mp_ + sp.Rational(69, 100) * mr + K)) == 0, "Phi/7500")
    return "symbolic"


@check("P2.5", "Lemma lem:test, the constants: |2 O12 - 1| <= t, |u^|^2 + |v^|^2 <= 1, ||D|| <= 2t^4, t/4 + t/8 + 2t <= 4t for 0 < t <= 1/2",
       rows=[("Sec. 4, Lemma lem:test", "|Psi - Phi(p,r)/7500| <= 4t for M >= 1, 0 < t <= 1/2", r"$\big|\Psi(L_*,f)-\Phi(p,r)/7500\big|\le4t$"),
             ("Sec. 4, proof of Lemma lem:test", "|2 O12 - 1| <= t, |K| <= 1/4, mu <= 1/4, |tr(OD)| <= 2t^4", r"Now $|2O_{12}-1|\le t$, $|K|\le\frac14$ by \eqref{eq:cs}, $\mu(p),\mu(r)\le\frac14$"),
             ("Sec. 4, proof of Lemma lem:test", "t/4 + t/8 + 2t <= 4t", r"The remainder is at most $\frac14t+\frac18t+2t\le4t$"),
             ("Sec. 4, proof of Lemma lem:test", "|tr(OD)| <= (|u^|^2 + |v^|^2)||D|| <= 2t^4", r"$|\tr(OD)|\le(|\hat u|^2+|\hat v|^2)\|D\|\le2t^4$")])
def test_constants():
    t = sp.symbols("t", positive=True)
    uh, vh, O, k, c0 = loads(t)
    e = sp.expand(2 * O[0][1] - 1)                      # = -107t/150 + 161t^2/5000
    need(sp.expand(e - (-sp.Rational(107, 150) * t + sp.Rational(161, 5000) * t ** 2)) == 0, "2 O12 - 1")
    # on (0, 1/2]: e/t is increasing from -107/150 and stays in [-1, 0]
    for tv in (sp.Rational(1, 10 ** 9), sp.Rational(1, 2)):
        need(-1 <= (e / t).subs(t, tv) <= 0, "|2 O12 - 1| <= t")
    nrm = sp.expand(uh[0] ** 2 + uh[1] ** 2 + vh[0] ** 2 + vh[1] ** 2)
    for tv in (sp.Rational(0), sp.Rational(1, 2)):        # a convex quadratic in t: check the ends
        need(nrm.subs(t, tv) <= 1, "|u^|^2 + |v^|^2")
    need(sp.Poly(nrm, t).degree() == 2 and sp.Poly(nrm, t).LC() > 0, "convex in t")
    need(1 / (1 - sp.Rational(1, 2)) == 2, "t^4/(1-t) <= 2t^4")
    need((sp.Rational(69, 100) ** 2 + sp.Rational(7, 300) ** 2) / 4 <= sp.Rational(1, 8), "mu(p) + mu(r) <= 1/4")
    need(sp.Rational(1, 4) + sp.Rational(1, 8) + 2 <= 4, "4t")
    return "exact; |2 O12 - 1|/t <= 107/150, (69/100)^2/4 = 0.119 <= 1/8"


@check("P2.6", "Lemma lem:test on random laminates, exactly: |Psi - Phi(p,r)/7500| <= 4t for M >= 1, t <= 1/2",
       rows=[])
def test_laminates():
    rng = random.Random(SEED + 6)
    worst = 0.0
    for _ in range(80):
        lam = lm.random_laminate(rng, 1, 4)
        M = Fr(rng.choice([1, 2, 7, 50, 10 ** 4]))
        t = Fr(rng.randint(1, 50), 100)
        Ls = lam.layered(*pair(M, t))
        mp_, mr, K = moments(lam, M)
        gap = abs(Psi(Ls, lam.f, t) - Phi(lam.f, mp_, mr, K) / 7500)
        need(gap <= 4 * t, f"|Psi - Phi/7500| = {float(gap)} > 4t = {float(4 * t)}")
        worst = max(worst, float(gap / t))
    return f"80 random laminates, t in [1/100, 1/2], M in [1, 10^4]; largest |Psi - Phi/7500|/t = {worst:.3f} (bound 4)"


@check("P2.7", "Lemmas lem:exp and lem:test on discretised periodic cells (four rectangles and random, 15x15, M = 10, t = 1/10)",
       rows=[])
def exp_test_cells():
    nrng = np.random.default_rng(SEED + 7)
    out = []
    for k in range(3):
        chi = torus.four_rectangles(15)[0] if k == 0 else torus.random_cell(nrng, 15)
        T = torus.Torus(chi)
        M, t = 10.0, 0.1
        L0, L1 = pair(M, t)
        Ls = T.effective(np.array(L0, float), np.array(L1, float))
        need(np.abs(Ls[1:3][:, [0, 3]]).max() < 1e-9, "L_* U a not in the range of U")
        p = lambda n1, n2: n1 ** 2 / (n1 ** 2 + M * n2 ** 2)
        r = lambda n1, n2: n2 ** 2 / (M * n1 ** 2 + n2 ** 2)
        mp_, mr, K = T.mu(p), T.mu(r), T.K(p, r)
        H = Ls[np.ix_([0, 3], [0, 3])]
        f = T.f
        D = H - np.array([[1 - t * t * mr, t * f + t ** 3 * K], [t * f + t ** 3 * K, 1 - t * t * mp_]])
        nD = np.linalg.norm(D, 2)
        need(nD <= t ** 4 / (1 - t) + 1e-10, f"||D|| = {nD}")
        uh = [0.5 - 0.69 * t, 0.5 - 7 / 300 * t]
        O12 = uh[0] * uh[1] + 0.25
        kk = 9 * t ** 3 / 2500 - 2 * t * O12
        c0 = uh[0] ** 2 + uh[1] ** 2 - 0.5 - 9 * t ** 3 / 7500
        u = np.array([uh[0], 0, 0, uh[1]])
        v = np.array([0.5, 0, 0, -0.5])
        Ps = (u @ Ls @ u - v @ Ls @ v + kk * f - c0) / t ** 3
        gap = abs(Ps - Phi(f, mp_, mr, K) / 7500)
        need(gap <= 4 * t + 1e-6, f"gap {gap}")
        out.append(f"||D||/(t^4/(1-t)) = {nD / (t ** 4 / (1 - t)):.2f}, gap/t = {gap / t:.2f}")
    return "; ".join(out) + " (float64)"


@check("P2.8", "Lemma lem:cell, the constants: 25^2 + 75^2, 6875, 11875, 18750, the coefficient -2 F xi1 F xi2, |F xi(m)| <= 1/(pi|m|), 8 zeta(3)/pi^3 < 1",
       rows=[("Sec. 4, Lemma lem:cell", "Phi_sq(p,r) <= 18750/sqrt(M)", r"$\ \Phi_\sq(p,r)\le18750/\sqrt M$"),
             ("Sec. 4, (eq:Phigen)", "Phi(p,r) = <(1-chi)rho0^2 + chi rho1^2> + 625 mu(p + 9r - (p-3r)^2)", r"\Phi(p,r)=\bav{(1-\chi)\rho_0^2+\chi\rho_1^2}+625\,\mu\big(p+9r-(p-3r)^2\big)"),
             ("Sec. 4, proof of Lemma lem:cell", "residuals 25 T_{p-iota1} chi -+ 75 T_{r-iota2} chi, bound (25^2 + 75^2) mu((p-iota1)^2 + (r-iota2)^2)", r"(25^2+75^2)\,\mu_\sq\big((p-\iota_1)^2+(r-\iota_2)^2\big)"),
             ("Sec. 4, proof of Lemma lem:cell", "Phi_sq(p,r) <= 6875 mu(p-iota1) + 11875 mu(r-iota2)", r"\Phi_\sq(p,r)\le6875\,\mu_\sq(p-\iota_1)+11875\,\mu_\sq(r-\iota_2)"),
             ("Sec. 4, proof of Lemma lem:cell", "Fourier coefficient -2 F xi1(nu1) F xi2(nu2), modulus <= 2/(pi^2 |nu1 nu2|); interval coefficient <= 1/(pi|m|)", r"is $-2\,\mathcal F\xi_1(\nu_1)\,\mathcal F\xi_2(\nu_2)$, of modulus at most $2/(\pi^2|\nu_1\nu_2|)$"),
             ("Sec. 4, proof of Lemma lem:cell", "16/pi^4 sum 1/l^2 sum 1/(k^2 + M l^2) <= 8 zeta(3)/(pi^3 sqrt M) < 1/sqrt M", r"\le\frac{8\,\zeta(3)}{\pi^3\sqrt M}<\frac1{\sqrt M}"),
             ("Sec. 4, proof of Lemma lem:cell", "int_0^inf (x^2 + M l^2)^-1 dx = pi/(2 sqrt(M) l)", r"\int_0^\infty(x^2+M\nu_2^2)^{-1}dx=\pi/(2\sqrt M\nu_2)"),
             ("Sec. 4, proof of Lemma lem:cell", "<Y^2> = 625 mu(p^2), <YZ> = 625 mu(pr), <Z^2> = 625 mu(r^2)", r"$\av{Y^2}=625\mu(p^2)$, $\av{YZ}=625\mu(pr)$ and $\av{Z^2}=625\mu(r^2)$"),
             ("Sec. 4, proof of Lemma lem:cell", "integrand 0 on the axes, at most p + 9r = (p-iota1) + 9(r-iota2); 0 <= p - iota1 <= 1, 0 <= r - iota2 <= 1", r"is at most $p+9r=(p-\iota_1)+9(r-\iota_2)$ elsewhere")])
def cell_constants():
    need(25 ** 2 + 75 ** 2 == 6250 and 6250 + 625 == 6875 and 6250 + 5625 == 11875 and 6875 + 11875 == 18750, "constants")
    p, r = sp.symbols("p r")
    F = p + 9 * r - (p - 3 * r) ** 2
    need(F.subs({p: 1, r: 0}) == 0 and F.subs({p: 0, r: 1}) == 0, "integrand vanishes on the axes")
    need(sp.expand(F - (p * (1 - p) + 9 * r * (1 - r) + 6 * p * r)) == 0, "F >= 0 for p, r in [0, 1]")
    need(625 + 6250 == 6875 and 9 * 625 + 6250 == 11875, "6875 mu(p-g) + 11875 mu(r-h)")
    # (eq:Phigen) itself is an identity in every geometry: test it on random laminates
    rng = random.Random(SEED + 8)
    for _ in range(60):
        lam = lm.random_laminate(rng, 1, 5)
        cof = [Fr(rng.randint(-6, 6), 4) for _ in range(4)]
        pf = lambda n, c=cof: c[0] + c[1] * n[0] * n[0]
        rf = lambda n, c=cof: c[2] + c[3] * n[0] * n[1]
        Y = [25 * x for x in lam.Ta(pf)]
        Z = [25 * x for x in lam.Ta(rf)]
        R = sum(w * ((1 - c) * (y - 3 * z + 3) ** 2 + c * (y + 3 * z - 6) ** 2) for w, c, y, z in zip(lam.w, lam.chi, Y, Z))
        rhs = R + 625 * lam.mu(lambda n: pf(n) + 9 * rf(n) - (pf(n) - 3 * rf(n)) ** 2)
        need(Phi(lam.f, lam.mu(pf), lam.mu(rf), lam.K(pf, rf)) == rhs, "(eq:Phigen)")
    # the Fourier coefficients of chi_sq at kl != 0, and |u^(k)| <= 1/(pi |k|)
    ks = np.arange(-60, 61)
    ch = cell.step_hat(cell.CHI, ks, ks)
    mixed = np.multiply.outer(ks != 0, ks != 0)
    dev = np.abs(ch - (-2) * np.multiply.outer(cell.uhat(ks), cell.what(ks)))[mixed].max()
    need(dev < 1e-15, f"{dev}")
    kk = ks[ks != 0]
    need(np.all(np.abs(cell.uhat(kk)) <= 1 / (np.pi * np.abs(kk)) + 1e-17) and np.all(np.abs(cell.what(kk)) <= 1 / (np.pi * np.abs(kk)) + 1e-17), "1/(pi|k|)")
    x, M, l = sp.symbols("x M l", positive=True)
    need(sp.simplify(sp.integrate(1 / (x ** 2 + M * l ** 2), (x, 0, sp.oo)) - sp.pi / (2 * sp.sqrt(M) * l)) == 0, "integral")
    need(sp.simplify(16 / sp.pi ** 4 * sp.pi / 2 - 8 / sp.pi ** 3) == 0, "16/pi^4 * pi/2 = 8/pi^3")
    # 8 zeta(3)/pi^3 < 1 in exact rationals: zeta(3) <= sum_{k<=20} k^-3 + 1/(2*20^2) and pi > 333/106
    z3 = sum(Fr(1, k ** 3) for k in range(1, 21)) + Fr(1, 800)
    c = 8 * z3 / Fr(333, 106) ** 3
    need(c < 1, str(float(c)))
    return f"exact and symbolic; (eq:Phigen) on 60 random laminates; 8 zeta(3)/pi^3 < {float(c):.5f} < 1 (rational bounds)"


@check("P2.9", "Lemma lem:cell, the series: closed forms of mu_sq(p - iota1), mu_sq(r - iota2), and mu <= 8 zeta(3)/(pi^3 sqrt M) < 1/sqrt M for M = 1 to 1e20",
       rows=[("Sec. 4, proof of Lemma lem:cell", "mu_sq(p - iota1) = sum |F chi(nu)|^2 nu1^2/(nu1^2 + M nu2^2), and the same for mu_sq(r - iota2)", r"The same bound holds for $\mu_\sq(r-\iota_2)$ with $\nu_1$ and $\nu_2$ exchanged.")])
def cell_series():
    mp.mp.dps = 30
    # the closed forms against direct sums (tail <= 1/(pi^2 K))
    Kn = 200000
    k = np.arange(1, Kn + 1, dtype=float)
    for c in (0.3, 2.0, 25.0):
        du = np.sum(np.sin(2 * np.pi * k / 5) ** 2 / (np.pi ** 2 * (k ** 2 + c ** 2)))
        dw = np.sum(np.sin(np.pi * k / 5) ** 2 / (np.pi ** 2 * (k ** 2 + c ** 2)))
        for d, cf in ((du, cell.S_u(c)), (dw, cell.S_w(c))):
            need(0 <= float(cf) - d <= 1 / (np.pi ** 2 * Kn) + 1e-12, f"closed form at c = {c}: {cf} vs {d}")
    # and against the double series in a box for M = 100
    K0 = 300
    ks = np.arange(-K0, K0 + 1, dtype=float)
    kk, ll = np.meshgrid(ks, ks, indexing="ij")
    mixed = (kk != 0) & (ll != 0)
    c2 = np.where(mixed, 4 * np.abs(np.multiply.outer(cell.uhat(ks), cell.what(ks))) ** 2, 0)
    box = float(np.sum(c2 * np.where(mixed, kk ** 2 / (kk ** 2 + 100 * ll ** 2 + (~mixed)), 0)))
    lo, hi = cell.mu_off_axes(100, "p")
    need(box <= float(hi) and float(lo) - box <= 16 / (5 * np.pi ** 2 * K0), "box sum vs closed form")
    zeta3 = mp.zeta(3)
    rows = []
    for M in (1, 10, 100, 10 ** 4, 10 ** 6, 10 ** 10, 10 ** 20):
        bound = 8 * zeta3 / (mp.pi ** 3 * mp.sqrt(M))
        for which in ("p", "r"):
            lo, hi = cell.mu_off_axes(M, which)
            need(hi <= bound < 1 / mp.sqrt(M), f"M = {M}: mu = {hi} > {bound}")
        rows.append((M, float(cell.mu_off_axes(M, "p")[1] * mp.sqrt(M)), float(cell.mu_off_axes(M, "r")[1] * mp.sqrt(M))))
    return ("sqrt(M) mu(p-iota1), sqrt(M) mu(r-iota2): " + "; ".join(f"M={M:.0e}: {a:.4f}, {b:.4f}" for M, a, b in rows)
            + f" (bound 8 zeta(3)/pi^3 = {float(8 * zeta3 / mp.pi ** 3):.4f})")


@check("P2.10", "Lemma lem:cell directly: Phi_sq(p, r) from the Fourier coefficients of the cell, with error bound, for M = 1 to 1e4",
       rows=[])
def cell_direct():
    rows = []
    for M in (1.0, 10.0, 100.0, 1000.0, 10000.0):
        out = cell.phi_cell(M, K0=400)
        mid = 6875 * float(out["mu_pg"][1]) + 11875 * float(out["mu_rh"][1])
        need(out["phi"] - out["err"] >= -1e-9, "Phi < 0")
        need(out["phi"] + out["err"] <= mid, f"M = {M}: Phi = {out['phi']} +- {out['err']} > 6875 mu(p-iota1) + 11875 mu(r-iota2) = {mid}")
        need(mid <= 18750 / np.sqrt(M), "18750/sqrt(M)")
        rows.append(f"M={M:.0e}: {out['phi']:.2f}+-{out['err']:.2f} <= {mid:.1f} <= {18750 / np.sqrt(M):.0f}")
    out = cell.phi_cell(1e20, K0=10)                   # at the paper's M only the chain is computable
    mid = 6875 * float(out["mu_pg"][1]) + 11875 * float(out["mu_rh"][1])
    need(mid <= 18750 / 1e10, "M = 1e20")
    rows.append(f"M=1e20: 6875 mu(p-iota1) + 11875 mu(r-iota2) = {mid:.3e} <= 1.875e-6")
    return "; ".join(rows)


@check("P2.11", "Theorem thm:p2, the margins: 1/(225*7500) - 4t > 5.5e-7, 18750/(7500 sqrt M) + 4t < 4.1e-8, distance > 5e-31, exactly",
       rows=[("Sec. 4, (eq:lamPsi)", "Psi(L_*, f) >= 1/(225*7500) - 4t > 5.5e-7 for every laminate", r"\Psi(L_*,f)\ \ge\ \frac1{225\cdot7500}-4t\ >\ 5.5\cdot10^{-7}"),
             ("Sec. 4, (eq:cellPsi)", "Psi(L_*sq, f0) <= 18750/(7500 sqrt M) + 4t < 4.1e-8", r"\Psi(L_{*\sq},f_0)\ \le\ \frac{18750}{7500\sqrt M}+4t\ <\ 4.1\cdot10^{-8}"),
             ("Sec. 4, proof of Thm thm:p2", "|Psi(C) - Psi(C')| <= (|u|^2 + |v|^2)||C - C'||/t^3 <= ||C - C'||/t^3", r"\le(|u|^2+|v|^2)\|C-C'\|/t^3\le\|C-C'\|/t^3"),
             ("Sec. 4, proof of Thm thm:p2", "(5.5e-7 - 4.1e-8) t^3 > 5e-31", r"(5.5\cdot10^{-7}-4.1\cdot10^{-8})\,t^3>5\cdot10^{-31}"),
             ("Sec. 4, Thm thm:p2", "||L_* - L_*sq|| >= 5e-31", r"\|L_*-L_{*\sq}\|\ \ge\ 5\cdot10^{-31}"),
             ("Sec. 1, Results", "no laminate of the same fraction within 5e-31", r"comes within $5\cdot10^{-31}$ of its effective tensor"),
             ("Sec. 4, after the proof of Thm thm:p2", "any M >= 1e20 serves", r"Any $M\ge10^{20}$ serves equally"),
             ("Sec. 4, Thm thm:p2", "L_*sq in G_{11/25} minus GL_{11/25}", r"Thus $L_{*\sq}\in G_{11/25}(L_1,L_0)\setminus GL_{11/25}(L_1,L_0)$")])
def p2_margins():
    t = T_P2
    lam_side = Fr(1, 225 * 7500) - 4 * t
    need(lam_side > Fr(55, 10 ** 8), f"{float(lam_side)}")
    sq = 10 ** 10
    need(sq * sq == M_P2, "sqrt M")
    cell_side = Fr(18750, 7500 * sq) + 4 * t
    need(cell_side < Fr(41, 10 ** 9), f"{float(cell_side)}")
    uh, vh, _, _, _ = loads(t)
    need(sum(x * x for x in uh) + sum(x * x for x in vh) <= 1, "|u|^2 + |v|^2 <= 1")
    need((Fr(55, 10 ** 8) - Fr(41, 10 ** 9)) * t ** 3 > Fr(5, 10 ** 31), "5e-31")
    need(Fr(1, 225) == Fr(1, 225) and lam_side - cell_side > 0, "")
    return (f"exact: laminates >= {float(lam_side):.4e}, cell <= {float(cell_side):.4e}, "
            f"distance >= {float((Fr(55, 10 ** 8) - Fr(41, 10 ** 9)) * t ** 3):.3e}; with the unrounded bounds {float((lam_side - cell_side) * t ** 3):.3e}")


@check("P2.12", "(eq:lamPsi) on random laminates at t = 1e-8, M = 1e20, exactly: Psi >= 5.5e-7, |Psi - Phi/7500| <= 4t, Phi >= 10/2213",
       rows=[])
def p2_laminates():
    rng = random.Random(SEED + 12)
    t, M = T_P2, M_P2
    L0, L1 = pair(M, t)
    low = None
    for _ in range(40):
        lam = lm.random_laminate(rng, 1, 4)
        Ls = lam.layered(L0, L1)
        mp_, mr, K = moments(lam, M)
        ph = Phi(lam.f, mp_, mr, K)
        ps = Psi(Ls, lam.f, t)
        need(ph >= BOUND, "Lemma lem:tree")
        need(abs(ps - ph / 7500) <= 4 * t, "Lemma lem:test")
        need(ps > Fr(55, 10 ** 8), f"Psi = {float(ps)}")
        low = ps if low is None else min(low, ps)
    return f"40 random laminates, exact rational arithmetic; smallest Psi = {float(low):.4e}"


@check("P2.13", "Theorem thm:p2 for N >= 3: with uncoupled potentials of conductivity I the effective tensor is block diagonal",
       rows=[("Sec. 4, Thm thm:p2", "n - 2 further uncoupled potentials of conductivity I", r"with $N-2$ further uncoupled potentials of conductivity $I$ in both phases")])
def p2_more_potentials():
    rng = random.Random(SEED + 13)
    for _ in range(15):
        lam = lm.random_laminate(rng, 1, 4)
        M, t = Fr(rng.choice([1, 3, 100])), Fr(1, rng.choice([3, 10]))
        L0, L1 = pair(M, t)
        big = lambda L: [r + [Fr(0)] * 2 for r in L] + [[Fr(0)] * 4 + [Fr(1), Fr(0)], [Fr(0)] * 4 + [Fr(0), Fr(1)]]
        S = lam.layered(big(L0), big(L1))
        need([r[:4] for r in S[:4]] == lam.layered(L0, L1), "first block")
        need(all(S[i][j] == (1 if i == j else 0) for i in range(4, 6) for j in range(6)) and all(S[i][j] == 0 for i in range(4) for j in (4, 5)), "blocks")
    return "15 random laminates with N = 3, exact"


@check("P2.14", "Theorem thm:p2': the second pair, the bracket, (eq:sandwich), (eq:reads) and the test S on random laminates at t = 1e-8, M = 1e40, exactly; the margins",
       rows=[("Sec. 4.3, Thm 5'", "N = 2, t = 10^-8, M >= 10^40, L~0 = L0, L~1 = L1 + e2 x e2 + e3 x e3", r"\tilde L_0=L_0,\qquad\tilde L_1=L_1+e_2\otimes e_2+e_3\otimes e_3"),
             ("Sec. 4.3, proof of Thm 5'", "e2 x e2 + e3 x e3 <= L1/M", r"e_2\otimes e_2+e_3\otimes e_3\preceq L_1/M"),
             ("Sec. 4.3, (eq:sandwich)", "e.L_* e <= e.L~_* e <= (1 + 1/M) e.L_* e", r"e\cdot L_*e\ \le\ e\cdot\tilde L_*e\ \le\ \bigl(1+\tfrac1M\bigr)\,e\cdot L_*e"),
             ("Sec. 4.3, proof of Thm 5'", "(M + chi) x^2 = M + chi + 2M(x-1) - 1/M + [(M + chi)(x-1)^2 + 2 chi (x-1) + 1/M], discriminant 4 - 4(M+1)/M < 0", r"(M+\chi)\,x^2=M+\chi+2M(x-1)-\frac1M+\Bigl[(M+\chi)(x-1)^2+2\chi(x-1)+\frac1M\Bigr]"),
             ("Sec. 4.3, (eq:reads)", "f - 1/M <= e2.L~_* e2 - M <= f", r"f-\frac1M\ \le\ e_2\cdot\tilde L_*e_2-M\ \le\ f"),
             ("Sec. 4.3, proof of Thm 5'", "u.L_* u <= 1, v.L_* v <= 1, -t < k < 0", r"$u\cdot L_*u\le1$ and $v\cdot L_*v\le1$, and $-t<k<0$"),
             ("Sec. 4.3, proof of Thm 5'", "the two differences lie in [0, 1/M] and k(e2.L~_* e2 - M - f) in [0, t/M]", r"the number $k\,(e_2\cdot\tilde L_*e_2-M-f)$ lies between $0$ and $t/M$"),
             ("Sec. 4.3, proof of Thm 5'", "distance >= (5.09e-31 - 4e-40)/(1 + t) > 5e-31", r"\ge(5.09\cdot10^{-31}-4\cdot10^{-40})/(1+t)>5\cdot10^{-31}"),
             ("Sec. 4.3, proof of Thm 5'", "|S(L~_*) - (u.L_* u - v.L_* v + k f)| <= 2/M", r"\Bigl|\,S(\tilde L_*)-\bigl(u\cdot L_*u-v\cdot L_*v+kf\bigr)\Bigr|\ \le\ \frac2M"),
             ("Sec. 4.3, proof of Thm 5'", "the two bounds differ by at least 5.09e-31 - 4e-40", r"The two bounds differ by at least $5.09\cdot10^{-31}-4\cdot10^{-40}$"),
             ("Sec. 4.3, proof of Thm 5'", "|S(C) - S(C')| <= (|u|^2 + |v|^2 + |k|)||C - C'|| <= (1 + t)||C - C'||", r"|S(C)-S(C')|\le(|u|^2+|v|^2+|k|)\,\|C-C'\|\le(1+t)\,\|C-C'\|"),
             ("Sec. 4.3, Thm 5'", "||L~_* - L~_*sq|| >= 5e-31", r"\|\tilde L_*-\tilde L_{*\sq}\|\ \ge\ 5\cdot10^{-31}"),
             ("Sec. 1, Results", "for a second explicit pair no laminate of any fraction comes that near", r"and for a second explicit pair no laminate of any fraction does")])
def p2_free():
    M, x, t = sp.symbols("M x t", positive=True)
    for chi in (0, 1):
        br = (M + chi) * (x - 1) ** 2 + 2 * chi * (x - 1) + 1 / M
        need(sp.simplify((M + chi) * x ** 2 - (M + chi + 2 * M * (x - 1) - 1 / M + br)) == 0, "the bracket")
    y = sp.Symbol("y", real=True)
    need(sp.simplify(sp.discriminant((M + 1) * y ** 2 + 2 * y + 1 / M, y) - (4 - 4 * (M + 1) / M)) == 0, "discriminant")
    L1s = sp.Matrix(pair(M, t)[1])
    D = (L1s / M - sp.diag(0, 1, 1, 0)).applyfunc(sp.simplify)
    need(D == sp.Matrix([[1 / M, 0, 0, t / M], [0, 0, 0, 0], [0, 0, 0, 0], [t / M, 0, 0, 1 / M]]), "L1/M - e2 x e2 - e3 x e3 is the block [[1, t], [t, 1]]/M, positive for t < 1")
    tt, MM = T_P2, Fr(10 ** 40)
    uh, vh, O, k, c0 = loads(tt)
    need(-tt < k < 0, "-t < k < 0")
    u, v, e2 = [uh[0], Fr(0), Fr(0), uh[1]], [vh[0], Fr(0), Fr(0), vh[1]], [Fr(0), Fr(1), Fr(0), Fr(0)]
    L0, L1 = pair(MM, tt)
    L1m = [r[:] for r in L1]
    L1m[1][1] += 1
    L1m[2][2] += 1
    need(max(la.quad(u, L0), la.quad(u, L1), la.quad(v, L0), la.quad(v, L1)) <= 1, "constant fields")
    need(sum(a * a for a in u) + sum(a * a for a in v) + abs(k) <= 1 + tt, "|u|^2 + |v|^2 + |k| <= 1 + t")
    S = lambda C: la.quad(u, C) - la.quad(v, C) + k * (la.quad(e2, C) - MM)
    rng = random.Random(SEED + 14)
    worst, low = Fr(0), None
    for _ in range(30):
        lam = lm.random_laminate(rng, 1, 4)
        A, B = lam.layered(L0, L1), lam.layered(L0, L1m)
        for e in (u, v, e2, [Fr(rng.randint(-3, 3)) for _ in range(4)]):
            need(la.quad(e, A) <= la.quad(e, B) <= (1 + 1 / MM) * la.quad(e, A), "(eq:sandwich)")
        need(lam.f - 1 / MM <= la.quad(e2, B) - MM <= lam.f, "(eq:reads)")
        need(all(0 <= la.quad(w, B) - la.quad(w, A) <= 1 / MM for w in (u, v)), "the two differences")
        need(0 <= k * (la.quad(e2, B) - MM - lam.f) <= tt / MM, "the third term")
        dev = abs(S(B) - (la.quad(u, A) - la.quad(v, A) + k * lam.f))
        need(dev <= 2 / MM, "2/M")
        worst = max(worst, dev * MM)
        need(S(B) >= c0 + Fr(55, 10 ** 8) * tt ** 3 - 2 / MM, "the laminate side")
        low = S(B) - c0 if low is None else min(low, S(B) - c0)
    need((Fr(55, 10 ** 8) - Fr(41, 10 ** 9)) * tt ** 3 - 4 / MM == Fr(509, 10 ** 33) - Fr(4, 10 ** 40), "5.09e-31 - 4e-40")
    need((Fr(509, 10 ** 33) - Fr(4, 10 ** 40)) / (1 + tt) > Fr(5, 10 ** 31), "distance")
    return (f"symbolic; 30 random laminates at t = 1e-8, M = 1e40, exact: largest M |S - (...)| = {float(worst):.3f} (bound 2), "
            f"smallest (S - c0)/t^3 = {float(low / tt ** 3):.4e} (bound 5.5e-7)")
