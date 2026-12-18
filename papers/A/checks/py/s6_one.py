"""Section 6: one potential. Lemmas lem:Y and lem:rank2, Theorem thm:one and its example."""
import random
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np
import sympy as sp

import laminate as lm
import linalg as la
import torus
from registry import check, need
from s2_setup import random_spd

SEED = 6
J2 = [[0, -1], [1, 0]]


def VSD(A, B, f):
    g = 1 - f
    return la.add(la.scal(g, A), la.scal(f, B)), la.add(la.scal(f, A), la.scal(g, B)), la.sub(B, A)


def formula(A, B, f, Y):
    """V - fg Delta (S + Y)^{-1} Delta of (eq:CY)."""
    V, S, D = VSD(A, B, f)
    return la.sub(V, la.scal(f * (1 - f), la.mul(D, la.mul(la.inv(la.add(S, Y)), D))))


def dualc(s):
    """sigma^d = J sigma^{-1} J^T."""
    return la.mul(J2, la.mul(la.inv(s), la.T(J2)))


def unordered_noncommuting(A, B):
    D = la.sub(B, A)
    return la.det2(D) < 0 and la.mul(A, B) != la.mul(B, A)


def random_pair(rng):
    while True:
        A, B = random_spd(rng, 2), random_spd(rng, 2)
        if unordered_noncommuting(A, B):
            return A, B


@check("O.1", "Lemma lem:Y on random laminates of rank 3 to 5, exactly: Y from (eq:Ydef) is symmetric positive definite, (eq:CY) holds, a_- <= det Y <= a_+, and Y^d = Y/det Y",
       rows=[("Sec. 6, Lemma lem:Y, (eq:CY)", "sigma_* = V - fg Delta (S + Y)^-1 Delta and a_- <= det Y <= a_+", r"\sigma_*=V-fg\,\Delta(S+\Y)^{-1}\Delta ,\qquad\text{and}\qquad a_-\le\det\Y\le a_+"),
             ("Sec. 6, before Thm thm:one", "g = 1 - f, Delta = B - A, V = gA + fB, S = fA + gB", r"V=gA+fB,\qquad S=fA+gB"),
             ("Sec. 6, before Thm thm:one", "a_- <= a_+ the smaller and the larger of det A, det B", r"$a_-\le a_+$ for the smaller and the larger of $\det A$ and $\det B$"),
             ("Sec. 6, proof of Thm thm:one", "a stratified cell has the simple-laminate tensor V - fg Delta m m^T Delta/(m.Sm)", r"which is in $\mathcal L$, and equals $V-fg\,\Delta mm^T\Delta/(m\cdot Sm)$"),
             ("Sec. 6, proof of Lemma lem:Y", "the energy split e.Ve + 2fg e.Delta z + fg z.Sz + <w°.sigma w°>", r"&=e\cdot Ve+2fg\,e\cdot\Delta z+fg\,z\cdot Sz+\av{w^\circ\cdot\sigma w^\circ}"),
             ("Sec. 6, proof of Lemma lem:Y", "Y^d = J Y^-1 J^T = Y/det Y", r"\Y^d=J\Y^{-1}J^T=\Y/\det\Y"),
             ("Sec. 6, proof of Lemma lem:Y", "zeta(n_j Pi_j chi) = n_j ||Pi_j chi||^2/(fg)", r"$\zeta(n_j\,\Pi_j\chi)=n_j\|\Pi_j\chi\|^2/(fg)$"),
             ("Sec. 6, proof of Lemma lem:Y", "e.sigma_* e = e.Ve - fg e.Delta (S+Y)^-1 Delta e", r"$e\cdot\sigma_*e=e\cdot Ve-fg\,e\cdot\Delta(S+\Y)^{-1}\Delta e$"),
             ("Sec. 6, proof of Lemma lem:Y", "sigma^d = J sigma^-1 J^T = sigma/det sigma", r"For the dual conductivity $\sigma^d=J\sigma^{-1}J^T$")])
def lemma_Y_laminates():
    rng = random.Random(SEED + 1)
    lo = hi = None
    n = eq = 0
    while n < 40:
        lam = lm.random_laminate(rng, 3, 5)
        if lam.stratified() or len(lam.nodes) > 14:
            continue
        A, B = random_pair(rng) if n % 4 else (random_spd(rng, 2), random_spd(rng, 2))
        Y = lam.Ydef(A, B)
        need(Y[0][1] == Y[1][0] and la.pd2(Y), "Y not symmetric positive definite")
        need(lam.layered(A, B) == formula(A, B, lam.f, Y), "(eq:CY) fails")
        dA, dB = la.det2(A), la.det2(B)
        dY = la.det2(Y)
        need(min(dA, dB) <= dY <= max(dA, dB), f"det Y = {float(dY)} outside [{float(min(dA, dB))}, {float(max(dA, dB))}]")
        Yd = lam.Ydef(dualc(A), dualc(B))
        need(Yd == la.scal(1 / dY, Y), "Y^d != Y/det Y")
        # zeta of n_j Pi_j chi
        j = next(j for j in range(len(lam.nodes)) if any(lam.Pchi[j]))
        nj = lam.normals[j]
        zeta = [sum(w * c * x * nj[i] for w, c, x in zip(lam.w, lam.chi, lam.Pchi[j])) / (lam.f * (1 - lam.f)) for i in (0, 1)]
        need(zeta == [nj[i] * lam.norm2(lam.Pchi[j]) / (lam.f * (1 - lam.f)) for i in (0, 1)], "zeta")
        pos = (dY - min(dA, dB)) / (max(dA, dB) - min(dA, dB))
        eq += pos in (0, 1)
        lo = pos if lo is None else min(lo, pos)
        hi = pos if hi is None else max(hi, pos)
        n += 1
    # stratified laminates have the tensor of the simple laminate with the same normal and fraction
    m = 0
    while m < 15:
        nn = lm.rational_normal(rng)
        lam = lm.random_laminate(rng, 2, 4, normals=[nn])
        A, B = random_spd(rng, 2), random_spd(rng, 2)
        V, S, D = VSD(A, B, lam.f)
        mm = la.dot(nn, la.matvec(S, nn))
        Dm = la.matvec(D, nn)
        simple = [[V[i][j] - lam.f * (1 - lam.f) * Dm[i] * Dm[j] / mm for j in (0, 1)] for i in (0, 1)]
        need(lam.layered(A, B) == simple, "stratified")
        m += 1
    return (f"40 non-stratified laminates (30 unordered, non-commuting pairs), exact; (det Y - a_-)/(a_+ - a_-) in [{float(lo):.3f}, {float(hi):.3f}], "
            f"a bound attained exactly in {eq} of them (allowed: the inequalities are not strict); 15 stratified laminates")


@check("O.2", "Lemma lem:Y on discretised periodic cells (15x15): (eq:CY), a_- <= det Y <= a_+, Y^d = Y/det Y",
       rows=[])
def lemma_Y_cells():
    nrng = np.random.default_rng(SEED + 2)
    J = np.array([[0.0, -1.0], [1.0, 0.0]])
    margins = []
    for k in range(8):
        chi = torus.four_rectangles(15)[0] if k == 0 else torus.random_cell(nrng, 15)
        T = torus.Torus(chi)
        while True:
            G, H = nrng.normal(size=(2, 2)), nrng.normal(size=(2, 2))
            A, B = G @ G.T + 0.3 * np.eye(2), H @ H.T + 0.3 * np.eye(2)
            if np.linalg.det(B - A) < 0 and np.abs(A @ B - B @ A).max() > 0.1:
                break
        f, g = T.f, 1 - T.f
        Y = T.Ydef(A, B)
        Ls = T.effective(A, B)
        F = g * A + f * B - f * g * (B - A) @ np.linalg.inv(f * A + g * B + Y) @ (B - A)
        need(np.abs(F - Ls).max() < 1e-9, f"(eq:CY): {np.abs(F - Ls).max()}")
        dY, dA, dB = np.linalg.det(Y), np.linalg.det(A), np.linalg.det(B)
        lo, hi = min(dA, dB), max(dA, dB)
        need(lo - 1e-9 <= dY <= hi + 1e-9, f"det Y = {dY} outside [{lo}, {hi}]")
        d = lambda s: J @ np.linalg.inv(s) @ J.T
        need(np.abs(T.Ydef(d(A), d(B)) - Y / dY).max() < 1e-8, "Y^d")
        margins.append(min(dY - lo, hi - dY) / (hi - lo))
    return f"8 cells with random unordered non-commuting pairs; smallest relative distance of det Y to a bound: {min(margins):.3f} (float64, tolerance 1e-9)"


def rank2(A, B, f, Y, m, dps=50, lam=None):
    """The recipe of Lemma lem:rank2 in mpmath; returns the laminate data and checks its claims.
    With lam given (0 or 1 at the ends det Y = det A, det B) the equation det D_lambda = det Y is checked, not solved."""
    mp.mp.dps = dps
    g = 1 - f
    detY = la.det2(Y)
    D_ = lambda lam: lm.layer(B, A, m, lam)                    # simple laminate, fraction lam of B
    if lam is None:
        lo, hi = mp.mpf(0), mp.mpf(1)
        s0 = la.det2(D_(lo)) - detY
        for _ in range(dps * 4):                               # bisection for det D_lambda = det Y
            mid = (lo + hi) / 2
            if (la.det2(D_(mid)) - detY) * s0 > 0:
                lo = mid
            else:
                hi = mid
        lam = (lo + hi) / 2
    else:
        lam = mp.mpf(lam)
        need(abs(la.det2(D_(lam)) - detY) < mp.mpf(10) ** (10 - dps) * detY, "det D_lambda = det Y at the given lambda")
    D = D_(lam)
    y = la.matvec(la.add(Y, D), m)
    nn = mp.sqrt(y[0] ** 2 + y[1] ** 2)
    n = (-y[1] / nn, y[0] / nn)
    d = la.quad(m, Y) / la.quad(m, la.add(Y, D))
    al, be = (1 - d) * (1 - lam), (1 - d) * lam
    bq = 1 + f * be - g * al
    disc = bq ** 2 - 4 * f * be
    ph1, ph2 = (bq - mp.sqrt(disc)) / 2, (bq + mp.sqrt(disc)) / 2
    if lam == 0:                                               # beta = 0: the roots are 0 and 1 - g alpha
        need(abs(ph1) < mp.mpf(10) ** (10 - dps), "phi1 = 0 at lambda = 0")
        ph1 = mp.mpf(0)
    if lam == 1:                                               # alpha = 0: the roots are f beta and 1
        need(abs(ph2 - 1) < mp.mpf(10) ** (10 - dps), "phi2 = 1 at lambda = 1")
        ph2 = mp.mpf(1)
    th = (ph2 - f) / (ph2 - ph1)
    return dict(lam=lam, D=D, n=n, d=d, al=al, be=be, ph1=ph1, ph2=ph2, th=th)


def rank2_laminate(m, n, ph1, ph2, th):
    # a stack of fraction 0 or 1 of B is a pure phase
    stack = lambda ph: lm.Leaf(0) if ph == 0 else lm.Leaf(1) if ph == 1 else lm.Node(m, ph, lm.Leaf(1), lm.Leaf(0))
    return lm.Laminate(lm.Node(n, th, stack(ph1), stack(ph2)))


def rank2_check(A, B, f, Y, m, tol, lam=None):
    """Build the rank-two laminate of Lemma lem:rank2 and return the size of its miss."""
    r = rank2(A, B, f, Y, m, lam=lam)
    g = 1 - f
    ph1, ph2, th, d, al, be = r["ph1"], r["ph2"], r["th"], r["d"], r["al"], r["be"]
    need(0 <= ph1 < f < ph2 <= 1 and 0 < th < 1, "0 <= phi1 < f < phi2 <= 1, 0 < theta < 1")
    need((ph1 == 0) == (r["lam"] == 0) and (ph2 == 1) == (r["lam"] == 1), "phi1 = 0 only for lambda = 0, phi2 = 1 only for lambda = 1")
    need(0 < d < 1, "0 < d < 1")
    dl = ph1 - ph2
    ids = [ph1 * ph2 - f * be, (1 - ph1) * (1 - ph2) - g * al, th * (1 - th) * dl ** 2 - f * g * d, th * ph1 + (1 - th) * ph2 - f]
    need(max(abs(x) for x in ids) < tol, "(eq:ids)")
    # T^T D T = Y with T(xn + ym) = eta x n - y m/eta, eta^2 = (1-d)/d = m.Dm/m.Ym
    n = r["n"]
    eta = mp.sqrt((1 - d) / d)
    need(abs(eta ** 2 - la.quad(m, r["D"]) / la.quad(m, Y)) < tol, "eta")
    Bm = [[n[0], m[0]], [n[1], m[1]]]
    Tm = la.mul(Bm, la.mul([[eta, 0], [0, -1 / eta]], la.inv(Bm)))
    need(la.maxabs(la.sub(la.mul(la.T(Tm), la.mul(r["D"], Tm)), Y)) < tol, "T^T D T = Y")
    lam = rank2_laminate(m, n, ph1, ph2, th)
    need(abs(lam.f - f) < tol, "fraction")
    target = formula(A, B, f, Y)
    return la.maxabs(la.sub(lam.layered(A, B), target)) / la.maxabs(target), r


def mpmat(A):
    return [[mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x) for x in r] for r in A]


@check("O.3", "Lemma lem:rank2 on 400 random pairs that are neither ordered nor commuting, random f, admissible Y and m (50 digits)",
       rows=[("Sec. 6, Lemma lem:rank2", "lambda with det D_lambda = det Y; n perp (Y + D) m; d = m.Ym/m.(Y+D)m", r"$d=\dfrac{m\cdot\Y m}{m\cdot(\Y+D)m}$"),
             ("Sec. 6, Lemma lem:rank2", "alpha = (1-d)(1-lambda), beta = (1-d) lambda, roots of phi^2 - (1 + f beta - g alpha) phi + f beta, theta = (phi2 - f)/(phi2 - phi1)", r"$\alpha=(1-d)(1-\lambda)$, $\beta=(1-d)\lambda$, the roots $\varphi_1<\varphi_2$ of $\varphi^2-(1+f\beta-g\alpha)\varphi+f\beta$"),
             ("Sec. 6, Lemma lem:rank2", "0 <= phi1 < f < phi2 <= 1, 0 < theta < 1; tensor V - fg Delta (S+Y)^-1 Delta", r"Then $0\le\varphi_1<f<\varphi_2\le1$ and $0<\theta<1$"),
             ("Sec. 6, proof of Lemma lem:rank2", "T(xn + ym) = eta x n - y m/eta, eta^2 = (1-d)/d = m.Dm/m.Ym, T^T D T = Y", r"\eta^2=\frac{1-d}{d}=\frac{m\cdot Dm}{m\cdot\Y m}"),
             ("Sec. 6, proof of Lemma lem:rank2", "m.(Y + D)m > 0, n and m independent, 0 < d < 1", r"As $m\cdot(\Y+D)m>0$, the vectors $n$ and $m$ are independent and $0<d<1$"),
             ("Sec. 6, proof of Lemma lem:rank2", "minimum theta(1-theta)(1-d) l.Dl = fg (Tz).D(Tz); det T = -1; tensor V - fg Delta (S+Y)^-1 Delta", r"and their determinants agree since $\det T=-1$"),
             ("Sec. 6, proof of Lemma lem:rank2", "admissibility: r_B - r_A || m, z - (d/delta) r_A || m, delta z + alpha r_A + beta r_B || n; l = delta(x/d n - y/(1-d) m)", r"r_B-r_A\parallel m,\qquad z-\tfrac d\delta\,r_A\parallel m,\qquad\delta z+\alpha r_A+\beta r_B\parallel n")])
def lemma_rank2():
    rng = random.Random(SEED + 3)
    mp.mp.dps = 50
    worst = mp.mpf(0)
    nfield = 0
    for _ in range(400):
        A, B = (mpmat(X) for X in random_pair(rng))
        f = mp.mpf(rng.randint(1, 99)) / 100
        dA, dB = la.det2(A), la.det2(B)
        a, b = min(dA, dB), max(dA, dB)
        G = mpmat(random_spd(rng, 2))
        target = a + (b - a) * mp.mpf(rng.randint(1, 99)) / 100
        Y = la.scal(mp.sqrt(target / la.det2(G)), G)
        th = mp.mpf(rng.random()) * mp.pi
        m = (mp.cos(th), mp.sin(th))
        miss, r = rank2_check(A, B, f, Y, m, mp.mpf(10) ** -35)
        need(miss < mp.mpf(10) ** -30, f"rank-two laminate misses by {miss}")
        worst = max(worst, miss)
        if nfield < 100:
            fields_check(A, B, f, Y, m, r)
            nfield += 1
    return f"400 random pairs; largest relative miss of the layered tensor = {float(worst):.1e}; the field conditions checked on 100 of them"


def fields_check(A, B, f, Y, m, r):
    """The minimising fields of the rank-two laminate satisfy the conditions of the proof of Lemma lem:rank2:
    r_B - r_A || m, z - (d/delta) r_A || m, delta z + alpha r_A + beta r_B || n, l = delta (x/d n - y/(1-d) m),
    and the last term of (eq:en4) equals theta(1-theta)(1-d) l.Dl = fg (Tz).D(Tz)."""
    g = 1 - f
    n, d, al, be, ph1, ph2, th, lam_ = r["n"], r["d"], r["al"], r["be"], r["ph1"], r["ph2"], r["th"], r["lam"]
    lam = rank2_laminate(m, n, ph1, ph2, th)
    e = [mp.mpf(0.3), mp.mpf(-1.1)]
    E1B, E1A, E2B, E2A = lam.fields(A, B, 1, e)         # leaf order: stack 1 (B, A), stack 2 (B, A)
    z = [((1 - th) * ph2 * E2B[i] + th * ph1 * E1B[i]) / f - ((1 - th) * (1 - ph2) * E2A[i] + th * (1 - ph1) * E1A[i]) / g for i in (0, 1)]
    rA = [E1A[i] - E2A[i] for i in (0, 1)]
    rB = [E1B[i] - E2B[i] for i in (0, 1)]
    dl = ph1 - ph2
    cross = lambda a, b: a[0] * b[1] - a[1] * b[0]
    tol = mp.mpf(10) ** -30
    need(abs(cross([rB[i] - rA[i] for i in (0, 1)], m)) < tol, "r_B - r_A not parallel to m")
    need(abs(cross([z[i] - d / dl * rA[i] for i in (0, 1)], m)) < tol, "z - (d/delta) r_A not parallel to m")
    need(abs(cross([dl * z[i] + al * rA[i] + be * rB[i] for i in (0, 1)], n)) < tol, "not parallel to n")
    Bm = [[n[0], m[0]], [n[1], m[1]]]
    x, y = la.matvec(la.inv(Bm), z)
    ell = [(1 - lam_) * rA[i] + lam_ * rB[i] for i in (0, 1)]
    need(max(abs(ell[i] - dl * (x / d * n[i] - y / (1 - d) * m[i])) for i in (0, 1)) < tol, "l")
    eta = mp.sqrt((1 - d) / d)
    Tz = [eta * x * n[i] - y / eta * m[i] for i in (0, 1)]
    last = th * (1 - th) * (al * la.quad(rA, A) + be * la.quad(rB, B))
    need(abs(last - th * (1 - th) * (1 - d) * la.quad(ell, r["D"])) < tol, "minimum over r_A, r_B")
    need(abs(last - f * g * la.quad(Tz, r["D"])) < tol, "fg (Tz).D(Tz)")


@check("O.9", "Lemma lem:rank2 at the ends: det Y = det A with lambda = 0 (phi1 = 0, a pure stack of A), det Y = det B with lambda = 1 (phi2 = 1, a pure stack of B), and pairs with det A = det B (50 digits)",
       rows=[("Sec. 6, Lemma lem:rank2", "a_- <= det Y <= a_+, lambda in [0, 1], D_0 = A, D_1 = B", r"\item $\lambda\in[0,1]$ with $\det D_\lambda=\det\Y$, and $D=D_\lambda$,"),
             ("Sec. 6, Lemma lem:rank2", "phi1 = 0 only for lambda = 0, phi2 = 1 only for lambda = 1; a fraction 0 or 1 is a pure phase", r"with $\varphi_1=0$ only for $\lambda=0$ and $\varphi_2=1$ only for $\lambda=1$"),
             ("Sec. 6, proof of Lemma lem:rank2", "beta = 0 only for lambda = 0, alpha = 0 only for lambda = 1", r"Here $\beta=0$ only for $\lambda=0$ and $\alpha=0$ only for $\lambda=1$"),
             ("Sec. 6, proof of Lemma lem:rank2", "lambda = 0 or 1: one leaf of weight zero, the three conditions stand, same tensor", r"For $\lambda=0$ or $1$ one stack is a pure phase and one of the four leaves has weight zero")])
def lemma_rank2_ends():
    rng = random.Random(SEED + 9)
    mp.mp.dps = 50
    tol = mp.mpf(10) ** -35
    worst = mp.mpf(0)
    count = {"lambda = 0": 0, "lambda = 1": 0, "det A = det B": 0}
    for k in range(300):
        A, B = (mpmat(X) for X in random_pair(rng))
        f = mp.mpf(rng.randint(1, 99)) / 100
        G = mpmat(random_spd(rng, 2))
        th = mp.mpf(rng.random()) * mp.pi
        m = (mp.cos(th), mp.sin(th))
        if k % 3 == 2:
            # det A = det B: det Y = det A, and every lambda has det D_lambda = det A (checked inside rank2)
            B = la.scal(mp.sqrt(la.det2(A) / la.det2(B)), B)
            Y = la.scal(mp.sqrt(la.det2(A) / la.det2(G)), G)
            lams = (0, 1, mp.mpf(rng.randint(1, 99)) / 100)
            count["det A = det B"] += 1
        else:
            end = k % 3
            Y = la.scal(mp.sqrt(la.det2(B if end else A) / la.det2(G)), G)
            lams = (end,)
            count["lambda = 1" if end else "lambda = 0"] += 1
        for lam_ in lams:
            miss, r = rank2_check(A, B, f, Y, m, tol, lam=lam_)
            need(miss < mp.mpf(10) ** -30, f"lambda = {lam_}: the laminate misses by {miss}")
            need((r["be"] == 0) == (lam_ == 0) and (r["al"] == 0) == (lam_ == 1), "beta = 0 only for lambda = 0, alpha = 0 only for lambda = 1")
            worst = max(worst, miss)
    return ", ".join(f"{v} cases with {k_}" for k_, v in count.items()) + f"; largest relative miss of the layered tensor = {float(worst):.1e}"


@check("O.4", "Theorem thm:one: the tensor of every geometry tried (random laminates of rank 3 to 5, exact; discretised cells) is that of the rank-two laminate built from its Y",
       rows=[("Sec. 6, Thm thm:one", "every cell has the tensor of a laminate of rank at most two with fraction f", r"Every cell with fraction $f$ of $B$ has the effective tensor of a laminate of rank at most two with fraction $f$ of $B$"),
             ("Sec. 6, (eq:Gf)", "G_f = GL_f = closure of {V - fg Delta (S+Y)^-1 Delta : Y > 0, a_- <= det Y <= a_+}", r"G_f(B,A)=GL_f(B,A)=\overline{\big\{V-fg\,\Delta(S+\Y)^{-1}\Delta:\ \Y\succ0,\ a_-\le\det\Y\le a_+\big\}}"),
             ("Sec. 6, proof of Thm thm:one", "C(Y) is in L for every Y > 0 with a_- <= det Y <= a_+, the ends included", r"By Lemma~\ref{lem:rank2}, $C(\Y)\in\mathcal L$ for every symmetric $\Y\succ0$ with $a_-\le\det\Y\le a_+$"),
             ("Abstract", "1 potential: each cell of every pair of positive definite planar phases has the effective tensor of an explicit laminate of rank at most two", r"each cell has the effective tensor of an explicit laminate of rank at most two")])
def theorem_one():
    rng = random.Random(SEED + 4)
    mp.mp.dps = 50
    worst = worstb = 0.0
    n = nb = 0
    while n < 30:
        lam = lm.random_laminate(rng, 3, 5)
        if lam.stratified() or len(lam.nodes) > 14:
            continue
        A, B = random_pair(rng)
        Y = lam.Ydef(A, B)
        Ls = mpmat(lam.layered(A, B))
        th = mp.mpf(rng.random()) * mp.pi
        m = (mp.cos(th), mp.sin(th))
        dY, a_, b_ = la.det2(Y), min(la.det2(A), la.det2(B)), max(la.det2(A), la.det2(B))
        if a_ < dY < b_:
            r = rank2(mpmat(A), mpmat(B), mp.mpf(lam.f.numerator) / lam.f.denominator, mpmat(Y), m)
            lam2 = rank2_laminate(m, r["n"], r["ph1"], r["ph2"], r["th"])
            miss = la.maxabs(la.sub(lam2.layered(mpmat(A), mpmat(B)), Ls))
            need(miss < mp.mpf(10) ** -30, f"{miss}")
            worst = max(worst, float(miss))
        else:
            # det Y at an end: Lemma lem:rank2 with lambda = 0 (det Y = det A) or lambda = 1 (det Y = det B)
            r = rank2(mpmat(A), mpmat(B), mp.mpf(lam.f.numerator) / lam.f.denominator, mpmat(Y), m, lam=0 if dY == la.det2(A) else 1)
            lam2 = rank2_laminate(m, r["n"], r["ph1"], r["ph2"], r["th"])
            miss = la.maxabs(la.sub(lam2.layered(mpmat(A), mpmat(B)), Ls))
            need(miss < mp.mpf(10) ** -30, f"det Y at an end: {miss}")
            worstb = max(worstb, float(miss))
            nb += 1
        n += 1
    nrng = np.random.default_rng(SEED + 4)
    worstc = 0.0
    for k in range(5):
        T = torus.Torus(torus.four_rectangles(15)[0] if k == 0 else torus.random_cell(nrng, 15))
        A = np.array([[2.0, 0.9], [0.9, 1.0]])
        B = np.array([[0.6, -0.5], [-0.5, 3.0]])
        Y = T.Ydef(A, B)
        Ls = T.effective(A, B)
        r = rank2(mpmat(A), mpmat(B), mp.mpf(T.f), mpmat(Y), (mp.mpf(1), mp.mpf(0)), dps=30)
        lam2 = rank2_laminate((mp.mpf(1), mp.mpf(0)), r["n"], r["ph1"], r["ph2"], r["th"])
        miss = float(la.maxabs(la.sub(lam2.layered(mpmat(A), mpmat(B)), mpmat(Ls))))
        need(miss < 1e-9, f"cell {k}: {miss}")
        worstc = max(worstc, miss)
    return (f"30 laminates, largest miss {worst:.1e} ({nb} with det Y at an end, done with lambda = 0 or 1: miss <= {worstb:.1e}); "
            f"5 discretised cells (one the four rectangles), largest miss {worstc:.1e} (float64 Y)")


@check("O.5", "Theorem thm:one, rank two cannot be lowered: the checkerboard of I and 4I, Y = 2I, lambda = 1/2, D, n = e2, d = 5/9, alpha = beta = 2/9, theta = 1/2",
       rows=[("Sec. 6, proof of Thm thm:one", "simple laminate at f = 1/2: eigenvalues 8/5 and 5/2", r"A simple laminate with $f=\frac12$ has the eigenvalues $\frac85$ and $\frac52$"),
             ("Sec. 6, proof of Thm thm:one", "Y = 2I, lambda = 1/2, D = diag(8/5, 5/2), n = e2, d = 5/9, alpha = beta = 2/9, phi^2 - phi + 1/9, theta = 1/2",
              r"Lemma~\ref{lem:rank2} with $m=e_1$ gives $\lambda=\frac12$, $D=\diag(\frac85,\frac52)$, $n=e_2$, $d=\frac59$, $\alpha=\beta=\frac29$, the quadratic $\varphi^2-\varphi+\frac19$ and $\theta=\frac12$"),
             ("Sec. 6, proof of Thm thm:one", "phi1 = (3 - sqrt 5)/6, the laminate of Figure 2", r"This is the laminate of Figure~\ref{fig:stack}, with $\varphi_1=(3-\sqrt5)/6$"),
             ("Sec. 6, proof of Thm thm:one", "checkerboard of A = I, B = 4I: sigma_* = 2I", r"For the checkerboard of $A=I$ and $B=4I$, $\sigma_*=2I$"),
             ("Sec. 6, proof of Thm thm:one", "(eq:CY) gives Y = 2I", r"Here \eqref{eq:CY} gives $\Y=2I$")])
def checkerboard_example():
    A, B = sp.eye(2), 4 * sp.eye(2)
    f = sp.Rational(1, 2)
    g = 1 - f
    V, S, D = g * A + f * B, f * A + g * B, B - A
    y = sp.symbols("y", positive=True)
    sol = sp.solve(sp.Eq((V - f * g * D * (S + y * sp.eye(2)).inv() * D)[0, 0], 2), y)
    need(sol == [2], f"Y = {sol}")
    e1 = (sp.Integer(1), sp.Integer(0))
    simple = lambda lam: sp.Matrix(lm.layer([[4, 0], [0, 4]], [[1, 0], [0, 1]], e1, lam))
    need(simple(f) == sp.diag(sp.Rational(8, 5), sp.Rational(5, 2)), "simple laminate")
    lam = sp.symbols("lambda", positive=True)
    ls = [s for s in sp.solve(sp.Eq(sp.simplify(simple(lam).det()), 4), lam) if 0 < s < 1]
    need(ls == [sp.Rational(1, 2)], f"lambda {ls}")
    Dm = simple(sp.Rational(1, 2))
    Ym = 2 * sp.eye(2)
    yv = (Ym + Dm) * sp.Matrix([1, 0])
    need(yv[1] == 0, "n = e2")
    d = (Ym[0, 0]) / (Ym + Dm)[0, 0]
    need(d == sp.Rational(5, 9), str(d))
    al, be = (1 - d) * (1 - sp.Rational(1, 2)), (1 - d) * sp.Rational(1, 2)
    need(al == be == sp.Rational(2, 9), "alpha, beta")
    ph = sp.symbols("phi")
    quad = sp.expand(ph ** 2 - (1 + f * be - g * al) * ph + f * be)
    need(quad == ph ** 2 - ph + sp.Rational(1, 9), str(quad))
    r1, r2 = sorted(sp.solve(quad, ph), key=lambda z: float(z))
    need(sp.simplify(r1 - (3 - sp.sqrt(5)) / 6) == 0, "phi1")
    need(sp.simplify((r2 - f) / (r2 - r1) - sp.Rational(1, 2)) == 0, "theta")
    return "exact (sympy)"


@check("O.6", "Theorem thm:one, the side claims: (S + Y_eps)^-1 -> m m^T/(m.Sm) for stratified cells, and the change of variables sigma -> P sigma P^T/|det P| on laminates",
       rows=[("Sec. 6, proof of Thm thm:one", "Y_eps = eps m m^T + (c/eps) m^perp m^perp^T, (S + Y_eps)^-1 -> m m^T/(m.Sm)", r"because $(S+\Y_\epsilon)^{-1}\to mm^T/(m\cdot Sm)$"),
             ("Sec. 6, after Thm thm:one", "x -> Px replaces sigma by P sigma P^T/|det P|", r"replaces every conductivity $\sigma$ by $P\sigma P^T/|\det P|$")])
def side_claims():
    e, c, s11, s12, s22 = sp.symbols("epsilon c s11 s12 s22", positive=True)
    S = sp.Matrix([[s11, s12], [s12, s22]])
    for m in ((sp.Integer(1), sp.Integer(0)), (sp.Rational(3, 5), sp.Rational(4, 5))):
        mv, mp_ = sp.Matrix(m), sp.Matrix([-m[1], m[0]])
        Y = e * mv * mv.T + (c / e) * mp_ * mp_.T
        need(sp.simplify(Y.det() - c) == 0, "det Y_eps = c")
        lim = ((S + Y).inv()).applyfunc(lambda z: sp.limit(z, e, 0))
        need(sp.simplify(lim - mv * mv.T / (mv.T * S * mv)[0]) == sp.zeros(2), "limit")
    rng = random.Random(SEED + 6)
    for _ in range(30):
        lam = lm.random_laminate(rng, 1, 4)
        A, B = random_spd(rng, 2), random_spd(rng, 2)
        P = [[Fr(rng.randint(-4, 4)), Fr(rng.randint(-4, 4))] for _ in range(2)]
        if la.det2(P) == 0:
            continue
        PinvT = la.T(la.inv(P))
        tr = lambda s: la.scal(1 / abs(la.det2(P)), la.mul(P, la.mul(s, la.T(P))))
        def move(x):
            if isinstance(x, lm.Leaf):
                return lm.Leaf(x.label)
            return lm.Node(tuple(la.matvec(PinvT, list(x.n))), x.theta, move(x.first), move(x.second))
        need(lm.Laminate(move(lam.root)).layered(tr(A), tr(B)) == tr(lam.layered(A, B)), "change of variables")
    return "symbolic limit; change of variables on 30 random laminates, exact"


@check("O.7", "Lemma lem:rank2, the algebra: q(0) = f beta, q(1) = g alpha, q(f) = -fgd, the identities (eq:ids) and the energy (eq:en4) of the four leaf fields",
       rows=[("Sec. 6, proof of Lemma lem:rank2", "q(0) = f beta, q(1) = g alpha, q(f) = -fg(1 - alpha - beta) = -fgd", r"$q(0)=f\beta\ge0$, $q(1)=g\alpha\ge0$ and $q(f)=-fg(1-\alpha-\beta)=-fgd<0$"),
             ("Sec. 6, (eq:ids)", "phi1 phi2 = f beta, psi1 psi2 = g alpha, theta(1-theta) delta^2 = fgd, theta phi1 + (1-theta) phi2 = f", r"\varphi_1\varphi_2=f\beta,\qquad\psi_1\psi_2=q(1)=g\alpha,\qquad\theta(1-\theta)\delta^2=-q(f)=fgd"),
             ("Sec. 6, (eq:en4)", "energy e.Ve + 2fg e.Delta z + fg z.Sz + theta(1-theta)(alpha r_A.A r_A + beta r_B.B r_B)", r"e\cdot Ve+2fg\,e\cdot\Delta z+fg\,z\cdot Sz+\theta(1-\theta)\big(\alpha\,r_A\cdot Ar_A+\beta\,r_B\cdot Br_B\big)"),
             ("Sec. 6, proof of Lemma lem:rank2", "alpha r_A + beta r_B = (1-d) l, l = (1-lambda) r_A + lambda r_B", r"so that $\alpha r_A+\beta r_B=(1-d)\ell$"),
             ("Sec. 6, proof of Lemma lem:rank2", "leaf weights theta psi1, theta phi1, (1-theta) psi2, (1-theta) phi2 and the four leaf fields", r"of weights $\theta\psi_1,\theta\varphi_1,(1-\theta)\psi_2,(1-\theta)\varphi_2$")])
def rank2_algebra():
    f, d, lam, ph = sp.symbols("f d lambda phi", positive=True)
    g = 1 - f
    al, be = (1 - d) * (1 - lam), (1 - d) * lam
    q = ph ** 2 - (1 + f * be - g * al) * ph + f * be
    need(sp.expand(q.subs(ph, 0) - f * be) == 0 and sp.expand(q.subs(ph, 1) - g * al) == 0, "q(0), q(1)")
    need(sp.expand(q.subs(ph, f) + f * g * (1 - al - be)) == 0 and sp.expand(1 - al - be - d) == 0, "q(f)")
    # (eq:ids) and (eq:en4) on random instances, exactly (the roots are irrational: use 50 digits)
    rng = random.Random(SEED + 7)
    mp.mp.dps = 50
    worst = mp.mpf(0)
    for _ in range(100):
        A, B = (mpmat(X) for X in random_pair(rng))
        fv = mp.mpf(rng.randint(1, 99)) / 100
        dv, lv = mp.mpf(rng.randint(1, 99)) / 100, mp.mpf(rng.randint(1, 99)) / 100
        gv = 1 - fv
        a, b = (1 - dv) * (1 - lv), (1 - dv) * lv
        bq = 1 + fv * b - gv * a
        r = mp.sqrt(bq ** 2 - 4 * fv * b)
        p1, p2 = (bq - r) / 2, (bq + r) / 2
        th = (p2 - fv) / (p2 - p1)
        need(0 < p1 < fv < p2 < 1 and 0 < th < 1, "roots")
        e = [mp.mpf(rng.randint(-5, 5)) for _ in range(2)]
        z = [mp.mpf(rng.randint(-5, 5)) for _ in range(2)]
        rA = [mp.mpf(rng.randint(-5, 5)) for _ in range(2)]
        rB = [mp.mpf(rng.randint(-5, 5)) for _ in range(2)]
        ps1, ps2 = 1 - p1, 1 - p2
        E1A = [e[i] - fv * z[i] + (1 - th) * ps2 / gv * rA[i] for i in (0, 1)]
        E2A = [e[i] - fv * z[i] - th * ps1 / gv * rA[i] for i in (0, 1)]
        E1B = [e[i] + gv * z[i] + (1 - th) * p2 / fv * rB[i] for i in (0, 1)]
        E2B = [e[i] + gv * z[i] - th * p1 / fv * rB[i] for i in (0, 1)]
        wts = [th * ps1, th * p1, (1 - th) * ps2, (1 - th) * p2]
        mean = [sum(w * E[i] for w, E in zip(wts, (E1A, E1B, E2A, E2B))) for i in (0, 1)]
        need(max(abs(mean[i] - e[i]) for i in (0, 1)) < mp.mpf(10) ** -40, "mean e")
        en = sum(w * la.quad(E, M_) for w, E, M_ in zip(wts, (E1A, E1B, E2A, E2B), (A, B, A, B)))
        V, S, D = VSD(A, B, fv)
        f65 = (la.quad(e, V) + 2 * fv * gv * la.quad(e, D, z) + fv * gv * la.quad(z, S)
               + th * (1 - th) * (a * la.quad(rA, A) + b * la.quad(rB, B)))
        worst = max(worst, abs(en - f65))
        need(abs(en - f65) < mp.mpf(10) ** -35, f"(eq:en4): {en - f65}")
    return f"symbolic; (eq:en4) on 100 random instances, largest difference {float(worst):.1e} (50 digits)"


@check("O.8", "Section 6, relation to the earlier results: x -> Px on cells, simultaneous diagonalisation, and Lemmas lem:Y, lem:rank2 on cells periodic on a sheared lattice",
       rows=[("Sec. 6, Relation to the earlier results", "x -> Px maps a geometry periodic on a lattice to one on the image lattice and replaces sigma by P sigma P^T/|det P|", r"replaces every conductivity $\sigma$ by $P\sigma P^T/|\det P|$"),
             ("Sec. 6, Relation to the earlier results", "a suitable P makes A and B diagonal together", r"A suitable $P$ makes $A$ and $B$ diagonal together"),
             ("Sec. 6, after Thm thm:one", "both lemmas hold verbatim for cells periodic on any lattice, frequencies in the dual lattice", r"both hold verbatim for cells periodic on any lattice, with the frequencies in its dual lattice")])
def other_lattices():
    nrng = np.random.default_rng(SEED + 8)
    worst = 0.0
    for k in range(4):
        chi = torus.four_rectangles(15)[0] if k == 0 else torus.random_cell(nrng, 15)
        P = np.array([[1.0, 0.4], [-0.3, 1.2]]) if k % 2 == 0 else np.array([[0.7, -0.5], [0.2, 1.5]])
        T0, TP = torus.Torus(chi), torus.Torus(chi, lattice=P)
        A = np.array([[2.0, 0.9], [0.9, 1.0]])
        B = np.array([[0.6, -0.5], [-0.5, 3.0]])
        tr_ = lambda s: P @ s @ P.T / abs(np.linalg.det(P))
        # change of variables: the cell on P Z^2 with phases P s P^T/|det P| has the tensor P s_* P^T/|det P|
        d = np.abs(TP.effective(tr_(A), tr_(B)) - tr_(T0.effective(A, B))).max()
        need(d < 1e-9, f"change of variables: {d}")
        # Lemmas lem:Y and lem:rank2 on the sheared cell itself
        Y = TP.Ydef(A, B)
        Ls = TP.effective(A, B)
        f, g = TP.f, 1 - TP.f
        F = g * A + f * B - f * g * (B - A) @ np.linalg.inv(f * A + g * B + Y) @ (B - A)
        need(np.abs(F - Ls).max() < 1e-9, "(eq:CY) on the sheared cell")
        dY, dA, dB = np.linalg.det(Y), np.linalg.det(A), np.linalg.det(B)
        need(min(dA, dB) - 1e-9 <= dY <= max(dA, dB) + 1e-9, "det Y bounds on the sheared cell")
        r = rank2(mpmat(A), mpmat(B), mp.mpf(f), mpmat(Y), (mp.mpf(1), mp.mpf(0)), dps=30)
        lam2 = rank2_laminate((mp.mpf(1), mp.mpf(0)), r["n"], r["ph1"], r["ph2"], r["th"])
        miss = float(la.maxabs(la.sub(lam2.layered(mpmat(A), mpmat(B)), mpmat(Ls))))
        need(miss < 1e-9, f"rank-two laminate on the sheared cell: {miss}")
        worst = max(worst, d, miss)
    # simultaneous diagonalisation: P = Q^T A^{-1/2}, Q the eigenvectors of A^{-1/2} B A^{-1/2}
    rng = random.Random(SEED + 8)
    mp.mp.dps = 40
    for _ in range(50):
        A, B = (mp.matrix(mpmat(X)) for X in random_pair(rng))
        w, V = mp.eigsy(A)
        Ah = V * mp.diag([1 / mp.sqrt(x) for x in w]) * V.T
        w2, Q = mp.eigsy(Ah * B * Ah)
        Pm = Q.T * Ah
        for X in (Pm * A * Pm.T, Pm * B * Pm.T):
            need(abs(X[0, 1]) < mp.mpf(10) ** -30, "not diagonal")
    return f"4 sheared-lattice cells (15x15), largest discrepancy {worst:.1e} (float64); 50 random unordered pairs diagonalised together (40 digits)"
