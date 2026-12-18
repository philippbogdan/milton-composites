"""Section 2: geometries, projections, moments, the effective tensor, the four rectangles."""
import random
from fractions import Fraction as Fr

import sympy as sp

import cell
import laminate as lm
import linalg as la
from linalg import QC
from registry import check, need

SEED = 20261217


@check("S.1", "the four-rectangle cell: f0 = 2/5*4/5 + 3/5*1/5 = 11/25, exactly from the rectangles",
       rows=[("Sec. 2, The four rectangles", "chi = xi1 + xi2 - 2 xi1 xi2, f0 = 11/25", r"f_0=\av{\chi_\sq}=\tfrac25\cdot\tfrac45+\tfrac35\cdot\tfrac15=\tfrac{11}{25}")])
def four_rectangles():
    need(cell.F0 == Fr(11, 25), str(cell.F0))
    need(Fr(2, 5) * Fr(4, 5) + Fr(3, 5) * Fr(1, 5) == Fr(11, 25), "arithmetic")
    need(cell.CHI == [[0, 1], [1, 0]], str(cell.CHI))
    return "chi = 1 on [0,2/5)x[1/5,1) and [2/5,1)x[0,1/5); area 8/25 + 3/25"


@check("S.2", "laminates: the Pi_j are orthogonal projections and sum to phi - <phi> (eq:sum), on random trees",
       rows=[("Sec. 2, (eq:sum)", "sum_j Pi_j phi = phi - <phi>", r"\sum_j\Pi_j\phi=\phi-\av\phi")])
def projections():
    rng = random.Random(SEED)
    for _ in range(40):
        lam = lm.random_laminate(rng, 1, 4, need_both=False)
        n = len(lam.w)
        phi = [Fr(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(n)]
        psi = [Fr(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(n)]
        P, Q = lam.proj(phi), lam.proj(psi)
        m = lam.mean(phi)
        need(all(sum(P[j][i] for j in range(len(P))) == phi[i] - m for i in range(n)), "sum")
        PP = [lam.proj(P[j]) for j in range(len(P))]     # PP[j][k] = Pi_k Pi_j phi
        for j in range(len(P)):
            for k in range(len(P)):
                need(PP[j][k] == (P[j] if j == k else [0] * n), "Pi_k Pi_j = delta_jk Pi_j")
                if j != k:
                    need(sum(w * a * b for w, a, b in zip(lam.w, P[j], Q[k])) == 0, "orthogonal ranges")
    return "40 random laminates of rank 1 to 4, exact: Pi_k Pi_j = delta_jk Pi_j, orthogonal ranges, sum = phi - <phi>"


@check("S.3", "moments: total mass f(1-f) <= 1/4, <(T_a chi)(T_b chi)> = mu(ab), and (eq:cs) for real and complex a, b",
       rows=[("Sec. 2, after (eq:moments)", "mu has total mass f(1-f) <= 1/4", r"of total mass $\|\chi-f\|^2=f(1-f)\le\frac14$"),
             ("Sec. 2, (eq:cs)", "|K(a,b)| <= mu(|a|^2)^(1/2) mu(|b|^2)^(1/2)", r"|K(a,b)|\le\mu(|a|^2)^{1/2}\,\mu(|b|^2)^{1/2}")])
def moments():
    rng = random.Random(SEED + 1)
    worst = 0
    for _ in range(80):
        lam = lm.random_laminate(rng, 1, 5)
        need(lam.mu(lambda n: 1) == lam.f * (1 - lam.f) <= Fr(1, 4), "mass")
        cof = [Fr(rng.randint(-5, 5), 3) for _ in range(6)]
        a = lambda n, c=cof: c[0] + c[1] * n[0] * n[0] + c[2] * n[0] * n[1]
        b = lambda n, c=cof: c[3] + c[4] * n[1] * n[1] + c[5] * n[0] * n[1]
        Ta, Tb = lam.Ta(a), lam.Ta(b)
        need(sum(w * x * y for w, x, y in zip(lam.w, Ta, Tb)) == lam.mu(lambda n: a(n) * b(n)), "mu(ab)")
        K = lam.K(a, b)
        need(K * K <= lam.mu(lambda n: a(n) ** 2) * lam.mu(lambda n: b(n) ** 2), "(eq:cs) real")
        ac = lambda n, c=cof: QC(c[0] + c[1] * n[0], c[2] * n[1] + 1)
        bc = lambda n, c=cof: QC(c[3] * n[1], c[4] + c[5] * n[0] * n[0])
        Kc = lam.K(ac, bc)
        rhs = lam.mu(lambda n: ac(n).abs2()) * lam.mu(lambda n: bc(n).abs2())
        need(Kc.abs2() <= rhs, "(eq:cs) complex")
        if rhs:
            worst = max(worst, Kc.abs2() / rhs)
    return f"80 random laminates, exact; largest |K|^2/(mu mu) for complex a, b: {float(worst):.3f}"


@check("S.4", "laminates: the minimum (eq:min) over E^n equals the classical layering formula (n = 1, 2)",
       rows=[("Sec. 2, Effective tensor", "(eq:min) is the layering formula on laminates", r"Its minimum over $e_1,e_2$ is the classical formula for layering $L^{(1)}$ and $L^{(2)}$")])
def min_is_layering():
    rng = random.Random(SEED + 2)
    for k in range(40):
        lam = lm.random_laminate(rng, 1, 4)
        npot = 1 if k < 25 else 2
        L0, L1 = random_spd(rng, 2 * npot), random_spd(rng, 2 * npot)
        need(lam.minimised(L0, L1, npot) == lam.layered(L0, L1), "differ")
    return "40 random laminates (25 with n = 1, 15 with n = 2), exact equality"


def random_spd(rng, d, h=5):
    """A random symmetric positive definite rational matrix G G^T + I/4."""
    G = [[Fr(rng.randint(-h, h), rng.randint(1, 3)) for _ in range(d)] for _ in range(d)]
    return la.add(la.mul(G, la.T(G)), la.scal(Fr(1, 4), la.eye(d, Fr(1))))


@check("S.5", "conventions: J is the quarter turn, J E = D on laminates, and J D^{-1} J^T = D/det D",
       rows=[("Sec. 1, Conventions", "J = [[0,-1],[1,0]]", r"$J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ is the quarter turn"),
             ("Sec. 6, proof of Lemma lem:Y", "J D^{-1} J^T = D/det D", r"the identity $JD^{-1}J^T=D/\det D$")])
def conventions():
    J = sp.Matrix([[0, -1], [1, 0]])
    need(J * sp.Matrix([1, 0]) == sp.Matrix([0, 1]) and J ** 2 == -sp.eye(2), "J")
    a, b, c = sp.symbols("a b c")
    D = sp.Matrix([[a, b], [b, c]])
    need(sp.simplify(J * D.inv() * J.T - D / D.det()) == sp.zeros(2), "adjugate")
    # J E = D: Pi_j(Jw) = J Pi_j w is orthogonal to n_j when Pi_j w is parallel to n_j
    rng = random.Random(SEED + 3)
    for _ in range(20):
        lam = lm.random_laminate(rng, 1, 4)
        Bs = lam.field_basis(1)
        cvec = [Fr(rng.randint(-5, 5)) for _ in range(len(Bs[0][0]))]
        w = [la.matvec(B, cvec) for B in Bs]
        Jw = [[-v[1], v[0]] for v in w]
        P1, P2 = lam.proj([v[0] for v in Jw]), lam.proj([v[1] for v in Jw])
        for j, n in enumerate(lam.normals):
            need(all(P1[j][i] * n[0] + P2[j][i] * n[1] == 0 for i in range(len(w))), "JE not in D")
    return "symbolic; J E = D on 20 random laminates, exact"
