"""Section 3: Problem 5. Lemmas lem:res, lem:tree, lem:probe and the proof of Theorem thm:p5."""
import itertools
import random
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

import cell
import laminate as lm
import torus
from linalg import QC
from registry import check, need

SEED = 5
BOUND = Fr(10, 2213)


def Phi(f, mup, mur, K):
    """(eq:Phi): Phi(p, r) = 9 + 27 f + 175 mu(p) + 5175 mu(r) + 7500 K(p, r)."""
    return 9 + 27 * f + 175 * mup + 5175 * mur + 7500 * K


def coords(lam, cls):
    """X, Y, Z of the proof of Lemma lem:tree on the leaves, for classes cls[j] in 'XYZ'."""
    n = len(lam.w)
    S = {c: [sum(lam.Pchi[j][i] for j, cj in enumerate(cls) if cj == c) for i in range(n)] for c in "XYZ"}
    X = [25 * lam.f - 11 + 25 * x for x in S["X"]]
    return X, [25 * y for y in S["Y"]], [25 * z for z in S["Z"]]


def residual(lam, Y, Z):
    """R = <(1 - chi) rho0^2 + chi rho1^2>, rho0 = Y - 3Z + 3, rho1 = Y + 3Z - 6."""
    r0 = [y - 3 * z + 3 for y, z in zip(Y, Z)]
    r1 = [y + 3 * z - 6 for y, z in zip(Y, Z)]
    return sum(w * ((1 - c) * a * a + c * b * b) for w, c, a, b in zip(lam.w, lam.chi, r0, r1)), r0, r1


def Pxyz(X, Y, Z):
    return -X * Y + 9 * X * Z + 8 * Y * Z - 12 * X + 24 * Y - 36 * Z


def Gamma(X, Y, Z):
    """The comparison function of Step 3: b = P/10, omega = (2X/3, 4Y/3, 2Z)."""
    b = Pxyz(X, Y, Z) / 10
    om2 = (Fr(2, 3) * X) ** 2 + (Fr(4, 3) * Y) ** 2 + (2 * Z) ** 2
    if abs(b) < 1 and om2 < 1:
        return max(2 * abs(b), 1 + b * b - om2)
    return 2 * abs(b)


def points(lam, cls):
    """Step 1: the point of every leaf, built from the root (25f - 11, 0, 0) by moving the coordinate
    of the class of each node by 25 (fraction below the child - fraction below the node)."""
    out = []

    def frac(x):
        if isinstance(x, lm.Leaf):
            return Fr(x.label)
        return x.theta * frac(x.first) + (1 - x.theta) * frac(x.second)

    j = [0]

    def walk(x, pt):
        if isinstance(x, lm.Leaf):
            out.append(pt)
            return
        c = "XYZ".index(cls[j[0]])
        j[0] += 1
        fx = frac(x)
        for child in (x.first, x.second):
            q = list(pt)
            q[c] += 25 * (frac(child) - fx)
            walk(child, tuple(q))

    walk(lam.root, (25 * lam.f - 11, Fr(0), Fr(0)))
    return out


# ---------------------------------------------------------------- Lemma lem:res and the cell

@check("P5.1", "Lemma lem:res, the algebra: rho1^2 - rho0^2 = (6Z-9)(2Y-3) and the two means adding to (eq:R)",
       rows=[("Sec. 3, (eq:Phi)", "Phi = 9 + 27f + 175 mu(p) + 5175 mu(r) + 7500 K(p,r)", r"\Phi(p,r)=9+27f+175\,\mu(p)+5175\,\mu(r)+7500\,K(p,r)"),
             ("Sec. 3, proof of Lemma lem:res", "<rho0^2> = 625 muY + 5625 muZ + 9", r"\av{\rho_0^2}=625\mu_{\mathcal Y}+5625\mu_{\mathcal Z}+9"),
             ("Sec. 3, proof of Lemma lem:res", "rho1^2 - rho0^2 = (6Z-9)(2Y-3) = 12YZ - 18Y - 18Z + 27", r"\rho_1^2-\rho_0^2=(6Z-9)(2Y-3)=12YZ-18Y-18Z+27"),
             ("Sec. 3, proof of Lemma lem:res", "<chi(rho1^2 - rho0^2)> = 7500 K - 450 muY - 450 muZ + 27 f", r"\av{\chi(\rho_1^2-\rho_0^2)}=7500K_{\mathcal Y\mathcal Z}-450\mu_{\mathcal Y}-450\mu_{\mathcal Z}+27f"),
             ("Sec. 3, proof of Lemma lem:res", "<Y> = <Z> = <YZ> = 0, <Y^2> = 625 muY, <chi Y> = 25 muY", r"By orthogonality $\av Y=\av Z=\av{YZ}=0$, $\av{Y^2}=625\mu_{\mathcal Y}$ and $\av{\chi Y}=25\mu_{\mathcal Y}$")])
def res_algebra():
    Y, Z, f, mY, mZ, K, chi = sp.symbols("Y Z f muY muZ K chi")
    r0, r1 = Y - 3 * Z + 3, Y + 3 * Z - 6
    need(sp.expand(r1 ** 2 - r0 ** 2 - (6 * Z - 9) * (2 * Y - 3)) == 0, "factor")
    need(sp.expand((6 * Z - 9) * (2 * Y - 3) - (12 * Y * Z - 18 * Y - 18 * Z + 27)) == 0, "expand")
    # the means, as linear maps on monomials: <Y> = <Z> = <YZ> = 0, <Y^2> = 625 muY, <chi Y> = 25 muY, ...
    E = {1: 1, Y: 0, Z: 0, Y * Z: 0, Y ** 2: 625 * mY, Z ** 2: 625 * mZ}
    Ech = {1: f, Y: 25 * mY, Z: 25 * mZ, Y * Z: 625 * K}
    mean = lambda e, tab: sum(c * tab[sp.Mul(*[b ** p for b, p in zip((Y, Z), m)])] for m, c in sp.Poly(sp.expand(e), Y, Z).terms())
    m0 = mean(r0 ** 2, E)
    need(sp.expand(m0 - (625 * mY + 5625 * mZ + 9)) == 0, f"<rho0^2> = {m0}")
    m1 = mean(r1 ** 2 - r0 ** 2, Ech)
    need(sp.expand(m1 - (7500 * K - 450 * mY - 450 * mZ + 27 * f)) == 0, f"{m1}")
    need(sp.expand(m0 + m1 - Phi(f, mY, mZ, K)) == 0, "sum is (eq:R)")
    return "symbolic"


@check("P5.2", "Lemma lem:res, (eq:R), on random laminates with random disjoint classes, exactly",
       rows=[("Sec. 3, Lemma lem:res, (eq:R)", "<(1-chi)rho0^2 + chi rho1^2> = 9 + 27f + 175 muY + 5175 muZ + 7500 KYZ", r"\bav{(1-\chi)\rho_0^2+\chi\rho_1^2}=9+27f+175\,\mu_{\mathcal Y}+5175\,\mu_{\mathcal Z}+7500\,K_{\mathcal Y\mathcal Z}")])
def res_random():
    rng = random.Random(SEED)
    for _ in range(150):
        lam = lm.random_laminate(rng, 1, 6, need_both=False)
        cls = [rng.choice("XYZ") for _ in lam.nodes]
        _, Y, Z = coords(lam, cls)
        R, _, _ = residual(lam, Y, Z)
        Ys = [j for j, c in enumerate(cls) if c == "Y"]
        Zs = [j for j, c in enumerate(cls) if c == "Z"]
        mY = sum(lam.norm2(lam.Pchi[j]) for j in Ys)
        mZ = sum(lam.norm2(lam.Pchi[j]) for j in Zs)
        need(R == Phi(lam.f, mY, mZ, lam.Kclass(Ys, Zs)), "(eq:R) fails")
    # and on the discretised cell with random disjoint sets of lines
    nrng = np.random.default_rng(SEED)
    worst = 0.0
    for k in range(6):
        chi = torus.four_rectangles(25)[0] if k == 0 else torus.random_cell(nrng, 25)
        T = torus.Torus(chi)
        lines = np.unique(T.line[T.line > -10**9])
        pick = nrng.integers(0, 3, size=lines.size)
        Yf = 25 * T.proj_lines(lines[pick == 1], chi)
        Zf = 25 * T.proj_lines(lines[pick == 2], chi)
        lhs = np.mean((1 - chi) * (Yf - 3 * Zf + 3) ** 2 + chi * (Yf + 3 * Zf - 6) ** 2)
        mY, mZ = np.mean(Yf ** 2) / 625, np.mean(Zf ** 2) / 625
        rhs = Phi(T.f, mY, mZ, np.mean(chi * Yf * Zf) / 625)
        worst = max(worst, abs(lhs - rhs))
    need(worst < 1e-8, f"discrete cell: {worst}")
    return f"150 random laminates exact; 6 discretised cells (25x25), worst |lhs - rhs| = {worst:.1e}"


@check("P5.3", "the cell: Y = 15 xi1 - 6, Z = 5 xi2 - 1, rho0 = 15(xi1 - xi2), rho1 = 15(xi1 + xi2 - 1), residual 0 on every rectangle",
       rows=[("Sec. 3, proof of Lemma lem:res", "Y = 25(1/5 + 3/5 xi1 - 11/25) = 15 xi1 - 6", r"Y=25\big(\tfrac15+\tfrac35\xi_1-\tfrac{11}{25}\big)=15\xi_1-6"),
             ("Sec. 3, proof of Lemma lem:res", "Z = 25(2/5 + 1/5 xi2 - 11/25) = 5 xi2 - 1", r"Z=25\big(\tfrac25+\tfrac15\xi_2-\tfrac{11}{25}\big)=5\xi_2-1"),
             ("Sec. 3, proof of Lemma lem:res", "rho0 = 15(xi1 - xi2), rho1 = 15(xi1 + xi2 - 1)", r"So $\rho_0=15(\xi_1-\xi_2)$"),
             ("Sec. 3, Lemma lem:res", "iota1, iota2 the indicators of e1, e2: Phi_sq(iota1, iota2) = 0", r"Then $\Phi_\sq(\iota_1,\iota_2)=0$."),
             ("Sec. 3, Figure 3 caption", "the point (Z, Y): 25 times the centred averages over the row and the column", r"$25$ times the centred average of phase~1 over its row, $Z$, and over its column, $Y$")])
def cell_residual():
    for a in (0, 1):
        for b in (0, 1):
            u, w = 1 - a, 1 - b
            col = cell.column_average(cell.CHI)[a][b]
            row = cell.row_average(cell.CHI)[a][b]
            need(col == Fr(1, 5) + Fr(3, 5) * u and row == Fr(2, 5) + Fr(1, 5) * w, "averages")
            Y, Z = 25 * cell.TG[a][b], 25 * cell.TH[a][b]
            need(Y == 15 * u - 6 and Z == 5 * w - 1, "Y, Z")
            r0, r1 = Y - 3 * Z + 3, Y + 3 * Z - 6
            need(r0 == 15 * (u - w) and r1 == 15 * (u + w - 1), "rho")
            chi = cell.CHI[a][b]
            need((1 - chi) * r0 ** 2 + chi * r1 ** 2 == 0, "residual")
    return "exact on the four rectangles"


@check("P5.4", "the moments of the cell: mu(iota1) = 54/625, mu(iota2) = 4/625, K(iota1,iota2) = -144/15625, and Phi_sq(iota1,iota2) = 0 term by term",
       rows=[("Sec. 3, after Lemma lem:res", "mu_sq(iota1) = 54/625", r"$\mu_\sq(\iota_1)=54/625$"),
             ("Sec. 4, Figure 5 caption", "the mass 54/625 on the direction e1", r"keeps the mass $54/625$ on the direction $e_1$"),
             ("Sec. 3, after Lemma lem:res", "mu_sq(iota2) = 4/625", r"$\mu_\sq(\iota_2)=4/625$"),
             ("Sec. 3, after Lemma lem:res", "K_sq(iota1,iota2) = -144/15625", r"$K_\sq(\iota_1,\iota_2)=-144/15625$"),
             ("Sec. 3, after Lemma lem:res", "9 + 297/25 + 378/25 + 828/25 - 1728/25 = 0", r"9+\frac{297}{25}+\frac{378}{25}+\frac{828}{25}-\frac{1728}{25}=0")])
def cell_moments():
    mg = cell.mean(cell.times(cell.TG, cell.TG))
    mh = cell.mean(cell.times(cell.TH, cell.TH))
    K = cell.mean(cell.times(cell.CHI, cell.times(cell.TG, cell.TH)))
    need((mg, mh, K) == (Fr(54, 625), Fr(4, 625), Fr(-144, 15625)), f"{mg}, {mh}, {K}")
    terms = (27 * cell.F0, 175 * mg, 5175 * mh, 7500 * K)
    need(terms == (Fr(297, 25), Fr(378, 25), Fr(828, 25), Fr(-1728, 25)), str(terms))
    need(9 + sum(terms) == 0 and Phi(cell.F0, mg, mh, K) == 0, "sum")
    # independently, from the Fourier series: mu(g) = sum_{k != 0} |chi^(k,0)|^2 with tail <= 2 (9/25)/(pi^2 n)
    n = 10 ** 6
    k = np.arange(1, n + 1)
    sg = 2 * np.sum(np.abs(cell.step_hat(cell.CHI, k, np.array([0]))[:, 0]) ** 2)
    sh = 2 * np.sum(np.abs(cell.step_hat(cell.CHI, np.array([0]), k)[0]) ** 2)
    need(0 <= 54 / 625 - sg <= 2 * 0.36 / (np.pi ** 2 * n) + 1e-14, f"series mu(g) {sg}")
    need(0 <= 4 / 625 - sh <= 2 * 0.04 / (np.pi ** 2 * n) + 1e-14, f"series mu(h) {sh}")
    # and on the 25 x 25 discretised cell, where the column and row averages are the same
    T = torus.Torus(torus.four_rectangles(25)[0])
    g = lambda n1, n2: (np.abs(n2) < 1e-12) * 1.0
    h = lambda n1, n2: (np.abs(n1) < 1e-12) * 1.0
    d = max(abs(T.mu(g) - 54 / 625), abs(T.mu(h) - 4 / 625), abs(T.K(g, h) + 144 / 15625))
    need(d < 1e-12, f"discrete {d}")
    return "exact on the rectangles; Fourier series to 1e6 modes agree; 25x25 grid agrees to 1e-12"


@check("P5.5", "Figure 3: the four values of (Z, Y) lie on rho0 = 0 (phase 0) and rho1 = 0 (phase 1), so R = 0, the value that Figure 1 gives the cell",
       rows=[("Sec. 1, Figure 1 caption", "in the cell R = 0", r"In the cell $R=0$"),
             ("Sec. 3, Figure 3 caption", "phase 0 on the line rho0 = 0, phase 1 on the line rho1 = 0, R = 0", r"Phase~0 lies on the line $\rho_0=0$ and phase~1 on the line $\rho_1=0$")])
def hero_points():
    pts = []
    for a in (0, 1):
        for b in (0, 1):
            Y, Z, chi = 25 * cell.TG[a][b], 25 * cell.TH[a][b], cell.CHI[a][b]
            need((Y - 3 * Z + 3 if chi == 0 else Y + 3 * Z - 6) == 0, "off its line")
            pts.append((int(Z), int(Y), int(chi)))
    return "(Z, Y, phase) = " + ", ".join(map(str, sorted(pts)))


# ---------------------------------------------------------------- Lemma lem:tree, the algebra

@check("P5.6", "Step 2: P = -XY + 9XZ + 8YZ - 12X + 24Y - 36Z, affine in each variable, its two factorisations, <P> = -12(25f-11)",
       rows=[("Sec. 3, Step 2 of Lemma lem:tree", "P = rho0 rho1 - 2(l-14) rho0 + (l+11) rho1 = -XY + 9XZ + 8YZ - 12X + 24Y - 36Z", r"P=\rho_0\rho_1-2(\ell-14)\rho_0+(\ell+11)\rho_1=-XY+9XZ+8YZ-12X+24Y-36Z"),
             ("Sec. 3, Step 2", "the coefficients -2 and 1 are the ones that cancel Y^2 and Z^2", r"The two coefficients $-2$ and $1$ are the ones that cancel $Y^2$ and $Z^2$"),
             ("Sec. 3, Step 2", "phase 0 (l = -11): P = rho0(rho1 + 50); phase 1 (l = 14): P = rho1(rho0 + 25)", r"$P=\rho_0(\rho_1+50)$"),
             ("Sec. 3, Step 2", "<P> = -12(25f - 11)", r"$\av P=-12(25f-11)$"),
             ("Sec. 3, Step 1", "l = X + Y + Z = 25 chi - 11 on the leaves", r"$\ell:=X+Y+Z=25\chi-11$"),
             ("Sec. 3, Step 2", "phase 1 (l = 14): P = rho1(rho0 + 25)", r"On a leaf of phase~1, where $\ell=14$, $P=\rho_1(\rho_0+25)$"),
             ("Sec. 3, Step 1", "X = 25f - 11 + 25 sum_{j in X} Pi_j chi; the root point (25f - 11, 0, 0)", r"Let $X=25f-11+25\sum_{j\in\mathcal X}\Pi_j\chi$")])
def poly_P():
    X, Y, Z, a, b = sp.symbols("X Y Z a b")
    l = X + Y + Z
    r0, r1 = Y - 3 * Z + 3, Y + 3 * Z - 6
    P = sp.expand(r0 * r1 - 2 * (l - 14) * r0 + (l + 11) * r1)
    need(P == sp.expand(Pxyz(X, Y, Z)), f"P = {P}")
    need(all(sp.degree(P, v) == 1 for v in (X, Y, Z)), "not affine")
    gen = sp.Poly(sp.expand(r0 * r1 + a * (l - 14) * r0 + b * (l + 11) * r1), X, Y, Z)
    sol = sp.solve([gen.coeff_monomial(Y ** 2), gen.coeff_monomial(Z ** 2)], [a, b], dict=True)
    need(sol == [{a: -2, b: 1}], f"{sol}")
    need(sp.expand(P.subs(X, -11 - Y - Z) - (r0 * (r1 + 50)).subs(X, -11 - Y - Z)) == 0, "phase 0")
    need(sp.expand(P.subs(X, 14 - Y - Z) - (r1 * (r0 + 25)).subs(X, 14 - Y - Z)) == 0, "phase 1")
    need(sp.expand(P.subs({Y: 0, Z: 0}) + 12 * X) == 0, "P at the root")
    # on random laminates: <P> = P(root) exactly (P is affine along every layering)
    rng = random.Random(SEED + 6)
    for _ in range(60):
        lam = lm.random_laminate(rng, 1, 6, need_both=False)
        cls = [rng.choice("XYZ") for _ in lam.nodes]
        Xs, Ys, Zs = coords(lam, cls)
        need(all(x + y + z == 25 * c - 11 for x, y, z, c in zip(Xs, Ys, Zs, lam.chi)), "l")
        need(sum(w * Pxyz(x, y, z) for w, x, y, z in zip(lam.w, Xs, Ys, Zs)) == -12 * (25 * lam.f - 11), "<P>")
    return "symbolic; <P> = -12(25f-11) on 60 random laminates, exact"


@check("P5.7", "Step 3: the three slope bounds on |omega| < 1, the slopes of omega, the root and the leaves",
       rows=[("Sec. 3, Step 3", "|d_X P| >= 12 - sqrt(333)/4 > 7.4", r"|\partial_XP|&=|-12-Y+9Z|\ \ge 12-\tfrac14\sqrt{333}>7.4"),
             ("Sec. 3, Step 3", "|d_Y P| >= 24 - sqrt(73)/2 > 19.7", r"|\partial_YP|&=|24-X+8Z|\ \ge 24-\tfrac12\sqrt{73}>19.7"),
             ("Sec. 3, Step 3", "|d_Z P| >= 36 - sqrt(873)/2 > 21.2", r"|\partial_ZP|&=|-36+9X+8Y|\ \ge 36-\tfrac12\sqrt{873}>21.2"),
             ("Sec. 3, Step 3", "|omega'| = 2/3, 4/3, 2 and 0.74 > 2/3, 1.97 > 4/3, 2.12 > 2", r"As $0.74>\frac23$, $1.97>\frac43$ and $2.12>2$"),
             ("Sec. 3, Step 3", "(X,Y,Z) = (3/2 w1, 3/4 w2, 1/2 w3)", r"$(X,Y,Z)=(\frac32\omega_1,\frac34\omega_2,\frac12\omega_3)$"),
             ("Sec. 3, Step 3", "root: b = -6X/5, |omega| = 2|X|/3 <= |b|", r"At the root $b=-\frac65X$ and $|\omega|=\frac23|X|\le|b|$"),
             ("Sec. 3, Step 3", "leaf: 11 <= |l| <= 7/4 |omega|", r"$11\le|\ell|=|\frac32\omega_1+\frac34\omega_2+\frac12\omega_3|\le\frac74|\omega|$"),
             ("Sec. 3, Step 3", "b = P/10, omega = (2X/3, 4Y/3, 2Z)", r"Put $b=P/10$, $\omega=(2X/3,\,4Y/3,\,2Z)$"),
             ("Sec. 3, Step 3", "second derivative 2(b'^2 - |omega'|^2), |b'| = |dP|/10", r"is $2(b'^2-|\omega'|^2)$ with $|b'|=|\partial P|/10$"),
             ("Sec. 3, Step 3", "root: Gamma >= 1 + b^2 - |omega|^2 >= 1 or Gamma = 2|b| >= 2; leaf: Gamma = |P|/5", r"So $\Gamma\ge1+b^2-|\omega|^2\ge1$ if the root is in $\mathcal U$")])
def slopes():
    w1, w2, w3, X = sp.symbols("w1 w2 w3 X", real=True)
    sub = {sp.Symbol("X"): sp.Rational(3, 2) * w1, sp.Symbol("Y"): sp.Rational(3, 4) * w2, sp.Symbol("Z"): sp.Rational(1, 2) * w3}
    Xs, Ys, Zs = sp.symbols("X Y Z")
    P = Pxyz(Xs, Ys, Zs)
    out = []
    for v, const, rad, lower in ((Xs, -12, sp.sqrt(333) / 4, sp.Rational(37, 5)),
                                 (Ys, 24, sp.sqrt(73) / 2, sp.Rational(197, 10)),
                                 (Zs, -36, sp.sqrt(873) / 2, sp.Rational(106, 5))):
        d = sp.diff(P, v)
        need(sp.diff(d, v) == 0, "derivative not constant along its coordinate")
        lin = sp.expand(d.subs(sub)) - const
        coeffs = [lin.coeff(x) for x in (w1, w2, w3)]
        need(sp.simplify(sp.sqrt(sum(c ** 2 for c in coeffs)) - rad) == 0, f"Cauchy-Schwarz radius {coeffs}")
        m = abs(const) - rad                  # min of |d| on the ball, by Cauchy-Schwarz
        need(m > lower, f"{m} <= {lower}")
        need(lower / 10 > {Xs: sp.Rational(2, 3), Ys: sp.Rational(4, 3), Zs: 2}[v], "convexity margin")
        out.append(f"{float(m):.3f}")
    om = (sp.Rational(2, 3) * Xs, sp.Rational(4, 3) * Ys, 2 * Zs)
    need([sp.diff(o, v) for o, v in zip(om, (Xs, Ys, Zs))] == [sp.Rational(2, 3), sp.Rational(4, 3), 2], "omega'")
    need(sp.simplify(P.subs({Ys: 0, Zs: 0}) / 10 + sp.Rational(6, 5) * Xs) == 0, "b at the root")
    need(sp.Rational(2, 3) < sp.Rational(6, 5), "|omega| <= |b| at the root")
    need(sp.sqrt(sp.Rational(9, 4) + sp.Rational(9, 16) + sp.Rational(1, 4)) == sp.Rational(7, 4), "7/4")
    need(11 / sp.Rational(7, 4) > 1, "leaf outside U")
    return "minima on the ball " + ", ".join(out) + " (Cauchy-Schwarz, exact radicals)"


@check("P5.8", "Step 3: Gamma is convex along every line parallel to an axis; Gamma >= 1 at the root; the endpoint claims",
       rows=[("Sec. 3, Step 3", "Gamma = max(2|b|, 1 + b^2 - |omega|^2) in U, 2|b| outside", r"\Gamma=\max\big(2|b|,\ 1+b^2-|\omega|^2\big)\ \text{ in }\mathcal U"),
             ("Sec. 3, Figure 4 caption", "Gamma on the line Y = Z = 0: convex and at least 1, also at f = 11/25", r"It is convex and at least $1$ there, also at $f=11/25$ where $P$ vanishes."),
             ("Sec. 3, Figure 4, tick labels", "on Y = Z = 0 the set U is |X| < 5/6 (ticks -5/6, 5/6)", r"The comparison function $\Gamma$ on the line $Y=Z=0$"),
             ("Sec. 3, Step 3", "at an endpoint: phi = 2 - |omega|^2 <= 2|b| or phi = b^2 <= 2|b|", r"$\varphi=2-|\omega|^2\le2|b|$")])
def gamma_convex():
    rng = random.Random(SEED + 8)
    rnd = lambda s: Fr(rng.randint(-1000, 1000), 1000) * s
    n = 0
    for _ in range(40000):
        base = [rnd(Fr(3, 2)), rnd(Fr(3, 4)), rnd(Fr(1, 2))]       # near the ball |omega| < 1
        ax = rng.randrange(3)
        s = sorted(rnd(Fr(3)) for _ in range(3))
        if s[0] == s[2]:
            continue
        pts = []
        for si in s:
            q = list(base)
            q[ax] = base[ax] + si
            pts.append(Gamma(*q))
        lam_ = (s[1] - s[0]) / (s[2] - s[0])
        need(pts[1] <= (1 - lam_) * pts[0] + lam_ * pts[2], f"not convex at {base}, axis {ax}, {s}")
        n += 1
    for _ in range(2000):
        x = rnd(Fr(5))
        need(Gamma(x, 0, 0) >= 1, "root")
        a, b2 = sorted((rnd(Fr(5)), rnd(Fr(5))))           # convex on the line Y = Z = 0 (Figure 4)
        need(Gamma((a + b2) / 2, 0, 0) <= (Gamma(a, 0, 0) + Gamma(b2, 0, 0)) / 2, "convex on Y = Z = 0")
        b, om2 = rnd(Fr(1)), Fr(rng.randint(0, 1000), 1000)   # |b| <= 1, |omega|^2 <= 1
        need(2 - om2 <= 2 and b * b <= 2 * abs(b), "endpoints: 2 - |omega|^2 <= 2|b| at |b| = 1, b^2 <= 2|b|")
    # Figure 4: on the line Y = Z = 0, b = -6X/5 and |omega| = 2|X|/3, so U is the interval |X| < 5/6
    for x in (Fr(5, 6), -Fr(5, 6)):
        need(abs(Pxyz(x, 0, 0) / 10) == 1 and (Fr(2, 3) * x) ** 2 < 1, "the ends of U on Y = Z = 0 are at |b| = 1, inside |omega| < 1")
        inside, outside = x * Fr(999, 1000), x * Fr(1001, 1000)
        need(abs(Pxyz(inside, 0, 0) / 10) < 1 and abs(Pxyz(outside, 0, 0) / 10) > 1, "U on Y = Z = 0 is |X| < 5/6")
    return f"{n} exact chord tests on random axis lines through the ball; root bound on 2000 points; U on Y = Z = 0 is |X| < 5/6"


@check("P5.9", "Step 4: |rho1 + 50|, |rho0 + 25| written out, the second mean 2720 + 2<Y^2> + 18<Z^2> <= 11065/2, and 10/2213 > 1/225",
       rows=[("Sec. 3, Step 4", "rho1 + 50 = Y + 3Z + 44, rho0 + 25 = Y - 3Z + 28", r"\bav{(Y+3Z+44)^2+(Y-3Z+28)^2}"),
             ("Sec. 3, Step 4", "44^2 + 28^2 + 2<Y^2> + 18<Z^2> <= 2720 + 18*625 f(1-f) <= 11065/2", r"44^2+28^2+2\av{Y^2}+18\av{Z^2}\le2720+18\cdot625f(1-f)\le11065/2"),
             ("Sec. 3, Step 4", "25 <= (11065/2) R, so R >= 10/2213", r"So $25\le\frac{11065}{2}R$"),
             ("Sec. 3, Lemma lem:tree and (eq:Rbound)", "Phi(p,r) >= 10/2213 > 1/225", r"\Phi(p,r)\ \ge\ \frac{10}{2213}\ >\ \frac1{225}"),
             ("Sec. 1, Figure 1 caption", "in every laminate R >= 1/225", r"In every laminate $R\ge1/225$"),
             ("Sec. 3, Step 4", "<Y^2> + <Z^2> <= 625 ||chi - f||^2", r"using $\av{Y^2}+\av{Z^2}\le625\|\chi-f\|^2$")])
def step4():
    Y, Z, f = sp.symbols("Y Z f")
    need(sp.expand((Y + 3 * Z - 6) + 50 - (Y + 3 * Z + 44)) == 0 and sp.expand((Y - 3 * Z + 3) + 25 - (Y - 3 * Z + 28)) == 0, "shifts")
    sq = sp.expand((Y + 3 * Z + 44) ** 2 + (Y - 3 * Z + 28) ** 2)
    need(sq.coeff(Y, 1).coeff(Z, 1) == 0, "cross terms YZ do not cancel")
    need(sq.subs({Y: 0, Z: 0}) == 2720 == 44 ** 2 + 28 ** 2, "constant")
    need(sp.Poly(sq, Y, Z).coeff_monomial(Y ** 2) == 2 and sp.Poly(sq, Y, Z).coeff_monomial(Z ** 2) == 18, "squares")
    need(2720 + 18 * 625 * Fr(1, 4) == Fr(11065, 2), "11065/2")
    need(Fr(25) / Fr(11065, 2) == BOUND, "10/2213")
    need(BOUND > Fr(1, 225), "10/2213 > 1/225")
    return f"exact; 10/2213 = {float(BOUND):.6f} > 1/225 = {1 / 225:.6f}"


# ---------------------------------------------------------------- Lemma lem:tree on laminates

@check("P5.10", "Lemma lem:tree per assignment (eq:Rbound) on random laminates: Step 1 points, Jensen, <|P|> >= 5, Cauchy-Schwarz, R >= 10/2213",
       rows=[("Sec. 3, (eq:Rbound)", "R >= 10/2213 for every assignment of classes", r"R:=\bav{(1-\chi)\rho_0^2+\chi\rho_1^2}\ \ge\ \frac{10}{2213}"),
             ("Sec. 3, Step 3 heading", "<|P|> >= 5", r"\emph{Step 3: $\av{|P|}\ge5$.}"),
             ("Sec. 3, Step 1, (eq:jensen)", "Gamma(25f - 11, 0, 0) <= <Gamma(X, Y, Z)>", r"\Gamma(25f-11,0,0)\ \le\ \bav{\Gamma(X,Y,Z)}")])
def tree_per_assignment():
    rng = random.Random(SEED + 10)
    minR, minP = None, None
    for k in range(300):
        lam = lm.random_laminate(rng, 1, 7, need_both=False)
        cls = [rng.choice("XYZ") for _ in lam.nodes]
        X, Y, Z = coords(lam, cls)
        need(points(lam, cls) == list(zip(X, Y, Z)), "Step 1 points differ from (X, Y, Z)")
        R, r0, r1 = residual(lam, Y, Z)
        absP = sum(w * abs(Pxyz(x, y, z)) for w, x, y, z in zip(lam.w, X, Y, Z))
        for c, a0, a1, x, y, z in zip(lam.chi, r0, r1, X, Y, Z):
            need(Pxyz(x, y, z) == (a0 * (a1 + 50) if c == 0 else a1 * (a0 + 25)), "factorisation on a leaf")
            need(Gamma(x, y, z) == abs(Pxyz(x, y, z)) / 5, "Gamma at a leaf")
        need(Gamma(25 * lam.f - 11, 0, 0) <= sum(w * Gamma(x, y, z) for w, x, y, z in zip(lam.w, X, Y, Z)), "Jensen")
        need(absP >= 5, f"<|P|> = {absP}")
        S2 = sum(w * ((y + 3 * z + 44) ** 2 + (y - 3 * z + 28) ** 2) for w, y, z in zip(lam.w, Y, Z))
        need(S2 == 2720 + 2 * lam.norm2(Y) + 18 * lam.norm2(Z) <= Fr(11065, 2), "second mean")
        need(absP ** 2 <= R * S2, "Cauchy-Schwarz")
        need(R >= BOUND, f"R = {R} < 10/2213")
        minR = R if minR is None else min(minR, R)
        minP = absP if minP is None else min(minP, absP)
    return f"300 random laminates of rank 1 to 7, exact; smallest R = {float(minR):.4f} (bound {float(BOUND):.5f}), smallest <|P|> = {float(minP):.3f}"


def random_pr(rng):
    a, b = Fr(rng.randint(0, 12), 12), Fr(rng.randint(0, 12), 12)
    if a + b > 1:
        a, b = 1 - a, 1 - b
    return a, b


@check("P5.11", "Lemma lem:tree weighted: Phi(p, r) >= 10/2213 on random laminates and weights; Step 5 expectation by enumeration",
       rows=[("Sec. 3, Step 5", "E K_YZ = K(p,r) - sum_j p r <chi (Pi_j chi)^2> <= K(p,r)", r"\mathbb E\,K_{\mathcal Y\mathcal Z}=\sum_{j\ne k}p(n_j)r(n_k)\av{\chi\,\Pi_j\chi\,\Pi_k\chi}=K(p,r)-\sum_jp(n_j)r(n_j)\bav{\chi(\Pi_j\chi)^2}\le K(p,r)"),
             ("Sec. 3, Lemma lem:tree", "all p, r >= 0 with p + r <= 1", r"and for all functions $p,r\ge0$ of the direction with $p+r\le1$"),
             ("Sec. 3, Step 5", "Phi(p,r) >= E R >= 10/2213", r"Hence $\Phi(p,r)\ge\mathbb E\,R\ge10/2213$")])
def tree_weighted():
    rng = random.Random(SEED + 11)
    minPhi = None
    for k in range(300):
        pool = [lm.rational_normal(rng) for _ in range(rng.randint(1, 4))]
        lam = lm.random_laminate(rng, 1, 6, normals=pool, need_both=False)
        pr = {lm._line(n): random_pr(rng) for n in pool}
        p = lambda n: pr[lm._line(n)][0]
        r = lambda n: pr[lm._line(n)][1]
        val = Phi(lam.f, lam.mu(p), lam.mu(r), lam.K(p, r))
        need(val >= BOUND, f"Phi = {val}")
        minPhi = val if minPhi is None else min(minPhi, val)
        if len(lam.nodes) <= 6:                       # Step 5: the expectation over the 3^J assignments
            ER = 0
            for cls in itertools.product("XYZ", repeat=len(lam.nodes)):
                prob = 1
                for j, c in enumerate(cls):
                    pj, rj = p(lam.normals[j]), r(lam.normals[j])
                    prob *= {"Y": pj, "Z": rj, "X": 1 - pj - rj}[c]
                if prob:
                    ER += prob * residual(lam, *coords(lam, cls)[1:])[0]
            corr = sum(p(n) * r(n) * sum(w * c * x * x for w, c, x in zip(lam.w, lam.chi, lam.Pchi[j]))
                       for j, n in enumerate(lam.normals))
            need(ER == Phi(lam.f, lam.mu(p), lam.mu(r), lam.K(p, r) - corr), "E R formula")
            need(ER <= val, "E R <= Phi")
    return f"300 random laminates with repeated normals, exact; smallest Phi = {float(minPhi):.4f}"


def _fast_R(d, th, lab, cls):
    """R for the full tree of depth d in heap order (floats), by the points of Step 1."""
    n = 2 ** d
    fr = [0.0] * (2 * n)
    for i in range(n):
        fr[n + i] = float(lab[i])
    for v in range(n - 1, 0, -1):
        fr[v] = th[v] * fr[2 * v] + (1 - th[v]) * fr[2 * v + 1]
    pt = {1: [25 * fr[1] - 11, 0.0, 0.0]}
    wt = {1: 1.0}
    for v in range(1, n):
        for c, s in ((2 * v, th[v]), (2 * v + 1, 1 - th[v])):
            q = list(pt[v])
            q[cls[v]] += 25 * (fr[c] - fr[v])
            pt[c], wt[c] = q, wt[v] * s
    R = 0.0
    for i in range(n):
        _, Y, Z = pt[n + i]
        R += wt[n + i] * ((Y - 3 * Z + 3) ** 2 if lab[i] == 0 else (Y + 3 * Z - 6) ** 2)
    return R


def _to_laminate(d, th, lab):
    def build(v):
        if v >= 2 ** d:
            return lm.Leaf(lab[v - 2 ** d])
        return lm.Node((Fr(1), Fr(0)), Fr(th[v]).limit_denominator(10 ** 6), build(2 * v), build(2 * v + 1))
    return lm.Laminate(build(1))


@check("P5.12", "Lemma lem:tree against a local search for the smallest R over trees, shares, labels and classes",
       rows=[])
def tree_search():
    rng = random.Random(SEED + 12)
    best = (1e9, None)
    for d in (2, 3, 4, 5):
        n = 2 ** d
        for _ in range(12):
            th = [0.5] + [rng.uniform(0.05, 0.95) for _ in range(1, n)]
            lab = [rng.randint(0, 1) for _ in range(n)]
            cls = [0] + [rng.randrange(3) for _ in range(1, n)]
            cur = _fast_R(d, th, lab, cls)
            for it in range(600):
                th2, lab2, cls2 = list(th), list(lab), list(cls)
                m = rng.random()
                if m < 0.6:
                    v = rng.randrange(1, n)
                    th2[v] = min(0.999, max(0.001, th2[v] + rng.gauss(0, 0.15 if it < 300 else 0.03)))
                elif m < 0.8:
                    lab2[rng.randrange(n)] ^= 1
                else:
                    cls2[rng.randrange(1, n)] = rng.randrange(3)
                new = _fast_R(d, th2, lab2, cls2)
                if new < cur:
                    th, lab, cls, cur = th2, lab2, cls2, new
            if cur < best[0]:
                best = (cur, (d, th, lab, cls))
    d, th, lab, cls = best[1]
    lam = _to_laminate(d, th, lab)
    clsl = ["XYZ"[cls[v]] for v in _preorder(d)]
    R = residual(lam, *coords(lam, clsl)[1:])[0]
    need(abs(float(R) - best[0]) < 1e-3 * max(1, best[0]), "fast and exact evaluations disagree")
    need(R >= BOUND, f"R = {R} < 10/2213")
    return f"smallest R found {float(R):.4f} = {float(R / BOUND):.1f} x (10/2213), depth {d}, checked exactly"


def _preorder(d):
    out = []

    def walk(v):
        if v >= 2 ** d:
            return
        out.append(v)
        walk(2 * v)
        walk(2 * v + 1)
    walk(1)
    return out


# ---------------------------------------------------------------- Lemma lem:probe

def A_s(s):
    return [[1 + 0 * s, s], [s, 1 + 0 * s]]


VS = {"e1": (1, 0), "e2": (0, 1), "e1+e2": (1, 1)}


@check("P5.13", "Lemma lem:probe (eq:probe) on random laminates, exactly: |rho| <= 128 eps^4, with the constants of its proof",
       rows=[("Sec. 3, Lemma lem:probe", "0 < s < 1/2, 0 < eps <= 1/8, A_s = [[1,s],[s,1]], m_s = (v.n)^2/(1 + 2s n1 n2)", r"m_s(n)=\frac{(v\cdot n)^2}{1+2s\,n_1n_2}"),
             ("Sec. 3, (eq:probe)", "e.(sigma* - A_s)e = eps f - eps^2 mu(m_s) + eps^3 K(m_s,m_s) + rho, |rho| <= 128 eps^4", r"|\rho|\le128\,\varepsilon^4"),
             ("Sec. 3, proof of Lemma lem:probe", "n.A_s n = 1 + 2s n1 n2, z = 1 - eps T(chi z)", r"Since $n\cdot A_sn=1+2sn_1n_2$"),
             ("Sec. 3, proof of Lemma lem:probe", "0 <= m_s <= |v|^2/(1-s) <= 4", r"$0\le m_s\le|v|^2/(1-s)\le4$"),
             ("Sec. 3, proof of Lemma lem:probe", "sum_{i>=3} (4 eps)^i = 64 eps^3/(1 - 4 eps) <= 128 eps^3", r"\sum_{i\ge3}(4\varepsilon)^i=64\varepsilon^3/(1-4\varepsilon)\le128\varepsilon^3")])
def probe_laminates():
    s, e, n1, n2 = sp.symbols("s epsilon n1 n2", real=True)
    need(sp.expand((sp.Matrix([n1, n2]).T * sp.Matrix(A_s(s)) * sp.Matrix([n1, n2]))[0] - (n1 ** 2 + n2 ** 2 + 2 * s * n1 * n2)) == 0, "n.A n")
    need(sp.simplify((4 * e) ** 3 / (1 - 4 * e) - 64 * e ** 3 / (1 - 4 * e)) == 0, "geometric sum (4e)^3/(1-4e)")
    need(1 - 4 * Fr(1, 8) == Fr(1, 2) and Fr(2) / (1 - Fr(1, 2)) == 4, "eps <= 1/8 gives 1/(1-4eps) <= 2; |v|^2/(1-s) <= 2/(1/2)")
    rng = random.Random(SEED + 13)
    worst = Fr(0)
    for k in range(120):
        lam = lm.random_laminate(rng, 1, 4)
        sv = Fr(rng.randint(1, 49), 100)
        eps = Fr(1, rng.choice([8, 9, 12, 16, 40]))
        name = rng.choice(list(VS))
        v = VS[name]
        vv = v[0] ** 2 + v[1] ** 2
        ev = (Fr(v[0], vv), Fr(v[1], vv))
        As = A_s(sv)
        s1 = [[As[i][j] + eps * v[i] * v[j] for j in range(2)] for i in range(2)]
        S = lam.layered(As, s1)
        lhs = sum(ev[i] * (S[i][j] - As[i][j]) * ev[j] for i in range(2) for j in range(2))
        m = lambda n: (v[0] * n[0] + v[1] * n[1]) ** 2 / (1 + 2 * sv * n[0] * n[1])
        need(all(0 <= m(n) <= Fr(vv) / (1 - sv) <= 4 for n in lam.normals), "m_s bound")
        rho = lhs - (eps * lam.f - eps ** 2 * lam.mu(m) + eps ** 3 * lam.K(m, m))
        need(abs(rho) <= 128 * eps ** 4, f"|rho| = {float(abs(rho))} > 128 eps^4 = {float(128 * eps ** 4)}")
        worst = max(worst, abs(rho) / eps ** 4)
    return f"120 random laminates, s in (0,1/2), eps <= 1/8, all three v; largest |rho|/eps^4 = {float(worst):.3f} (bound 128)"


@check("P5.14", "Lemma lem:probe on discretised periodic cells (the four rectangles and random pixel cells, 15x15)",
       rows=[])
def probe_cells():
    nrng = np.random.default_rng(SEED + 14)
    worst = 0.0
    for k in range(4):
        chi = torus.four_rectangles(15)[0] if k == 0 else torus.random_cell(nrng, 15)
        T = torus.Torus(chi)
        for sv, eps in ((0.25, 1 / 8), (0.45, 1 / 16)):
            for v in VS.values():
                v = np.array(v, float)
                As = np.array([[1, sv], [sv, 1]])
                e = v / (v @ v)
                S = T.effective(As, As + eps * np.outer(v, v))
                lhs = e @ (S - As) @ e
                m = lambda n1, n2: (v[0] * n1 + v[1] * n2) ** 2 / (1 + 2 * sv * n1 * n2)
                rho = lhs - (eps * T.f - eps ** 2 * T.mu(m) + eps ** 3 * T.K(m, m))
                need(abs(rho) <= 128 * eps ** 4 + 1e-10, f"|rho| = {abs(rho)}")
                worst = max(worst, abs(rho) / eps ** 4)
    return f"4 cells x 2 (s, eps) x 3 v; largest |rho|/eps^4 = {worst:.3f} (bound 128), float64, tolerance 1e-10"


# ---------------------------------------------------------------- the proof of Theorem thm:p5

@check("P5.15", "proof of Thm thm:p5: the bounds 1, 1, 4 and 256 eps^4; the strip bounds for complex s on random laminates, exactly",
       rows=[("Sec. 3, proof of Thm thm:p5", "the three sequences are bounded by 1, 1 and 4", r"The three sequences are bounded, by $1$, $1$ and $4$"),
             ("Sec. 3, proof of Thm thm:p5", "within 256 eps^4, eps = 2^-i, i >= 3", r"\le256\,\varepsilon^4\qquad(\varepsilon=2^{-i})"),
             ("Sec. 3, proof of Thm thm:p5", "|1 + 2s n1 n2| >= 1 - |Re s|, |m_s| <= 2/(1 - |Re s|)", r"$|1+2sn_1n_2|\ge1-|\re s|$ because $|2n_1n_2|\le1$"),
             ("Sec. 3, proof of Thm thm:p5", "|mu(m_s)| <= (1/2)(1-|Re s|)^-1, |K(m_s,m_s)| <= (1-|Re s|)^-2", r"Their moduli are at most $\frac12(1-|\re s|)^{-1}$, because $\mu$ has mass at most $\frac14$, and $(1-|\re s|)^{-2}$")])
def strip_bounds():
    need(Fr(1) * 1 <= 1 and Fr(1, 4) * 4 == 1 and Fr(1, 4) * 16 == 4, "1, 1, 4: f <= 1, mu(m) <= 4/4, |K| <= mu(m^2) <= 16/4")
    need(2 * 128 == 256 and Fr(1, 2 ** 3) == Fr(1, 8), "256, eps <= 1/8")
    n1, n2 = sp.symbols("n1 n2", real=True)       # |2 n1 n2| <= n1^2 + n2^2 = 1
    need(sp.expand((n1 - n2) ** 2 - (n1 ** 2 + n2 ** 2 - 2 * n1 * n2)) == 0 and sp.expand((n1 + n2) ** 2 - (n1 ** 2 + n2 ** 2 + 2 * n1 * n2)) == 0, "|2 n1 n2| <= 1")
    rng = random.Random(SEED + 15)
    worst = 0.0
    for _ in range(80):
        lam = lm.random_laminate(rng, 1, 4)
        sre = Fr(rng.randint(-95, 95), 100)
        sv = QC(sre, Fr(rng.randint(-300, 300), 50))
        v = VS[rng.choice(list(VS))]
        m = lambda n: QC((v[0] * n[0] + v[1] * n[1]) ** 2) / (1 + 2 * sv * n[0] * n[1])
        a = 1 - abs(sre)
        for n in lam.normals:
            need((1 + 2 * sv * n[0] * n[1]).abs2() >= a * a, "|1 + 2 s n1 n2|")
            need(m(n).abs2() <= (2 / a) ** 2, "|m_s|")
        mu = lam.mu(m)
        K = lam.K(m, m)
        need(mu.abs2() <= (Fr(1, 2) / a) ** 2, "mu bound")
        need(K.abs2() <= (1 / a ** 2) ** 2, "K bound")
        worst = max(worst, float(K.abs2() * a ** 4))
    return f"80 random laminates with complex rational s, |Re s| < 1; largest |K|/(1-|Re s|)^-2 = {worst ** 0.5:.3f}"


@check("P5.16", "imaginary shear: (1 + i L q)^-1 = alpha - i L q alpha, c_v, the expansion identity, |q alpha| <= 1/(2L), (Lq alpha)^2 <= 4/3(alpha_L - alpha_2L)",
       rows=[("Sec. 3, proof of Thm thm:p5", "(1 + i L q)^-1 = alpha_L - i L q alpha_L", r"$(1+i\Lambda q)^{-1}=\alpha_\Lambda-i\Lambda q\alpha_\Lambda$"),
             ("Sec. 3, proof of Thm thm:p5", "c_v = n1^2, n2^2, 1 + q", r"that is $n_1^2$, $n_2^2$ and $1+q$ for the three $v$"),
             ("Sec. 3, proof of Thm thm:p5", "Re K(m_iL, m_iL) = K(c alpha, c alpha) - K(c L q alpha, c L q alpha)", r"\re K(m_{i\Lambda},m_{i\Lambda})=K(c_v\alpha_\Lambda,c_v\alpha_\Lambda)-K(c_v\Lambda q\alpha_\Lambda,c_v\Lambda q\alpha_\Lambda)"),
             ("Sec. 3, proof of Thm thm:p5", "kappa_{e1+e2} - kappa_e1 - kappa_e2 - 2K(p,r) = 2K(alpha, q alpha) + K(q alpha, q alpha) - beta_{e1+e2} + beta_e1 + beta_e2", r"\kappa_{e_1+e_2}-\kappa_{e_1}-\kappa_{e_2}-2K(p_\Lambda,r_\Lambda)=2K(\alpha_\Lambda,q\alpha_\Lambda)+K(q\alpha_\Lambda,q\alpha_\Lambda)-\beta_{e_1+e_2}+\beta_{e_1}+\beta_{e_2}"),
             ("Sec. 3, proof of Thm thm:p5", "|q alpha| <= 1/(2L), mu(q^2 alpha^2) <= 1/(16 L^2), mu(alpha^2) <= 1/4", r"$|q\alpha_\Lambda|\le1/(2\Lambda)$, so $\mu(q^2\alpha_\Lambda^2)\le1/(16\Lambda^2)$, while $\mu(\alpha_\Lambda^2)\le\frac14$"),
             ("Sec. 3, proof of Thm thm:p5", "c_v <= 1 for e1, e2 and <= 2 for e1+e2, so |beta_e1+e2| + |beta_e1| + |beta_e2| <= 6 mu((L q alpha)^2)", r"\le6\,\mu\big((\Lambda q\alpha_\Lambda)^2\big)"),
             ("Sec. 3, proof of Thm thm:p5", "(L q alpha)^2 <= 4 L^2 q^2/((1+L^2q^2)(1+4L^2q^2)) = 4/3 (alpha_L - alpha_2L)", r"=\tfrac43(\alpha_\Lambda-\alpha_{2\Lambda})"),
             ("Sec. 3, proof of Thm thm:p5", "q = 2 n1 n2, alpha_L = (1 + L^2 q^2)^-1", r"write $q=2n_1n_2$ and $\alpha_\Lambda=(1+\Lambda^2q^2)^{-1}$"),
             ("Sec. 3, proof of Thm thm:p5", "(1+q) alpha_L = p_L + r_L + q alpha_L", r"Since $(1+q)\alpha_\Lambda=p_\Lambda+r_\Lambda+q\alpha_\Lambda$")])
def shear_algebra():
    L, q, n1, n2, th = sp.symbols("Lambda q n1 n2 theta", real=True)
    x = sp.symbols("x", nonnegative=True)
    al = lambda Lm: 1 / (1 + Lm ** 2 * q ** 2)
    need(sp.simplify(1 / (1 + sp.I * L * q) - (al(L) - sp.I * L * q * al(L))) == 0, "inverse")
    need(sp.expand((n1 + n2) ** 2 - (1 + 2 * n1 * n2)).subs(n1 ** 2, 1 - n2 ** 2) == 0, "c_v for e1+e2")
    # |q|/(1 + L^2 q^2) <= 1/(2L)  <=>  (1 - L|q|)^2 >= 0
    need(sp.expand((1 + L ** 2 * q ** 2) - 2 * L * q - (1 - L * q) ** 2) == 0, "AM-GM")
    need(Fr(1, 4) * Fr(1, 4) == Fr(1, 16), "mu mass 1/4 times (1/(2L))^2")
    # with x = L^2 q^2: x/(1+x)^2 <= 4x/((1+x)(1+4x)) = (4/3)(1/(1+x) - 1/(1+4x))
    lhs, mid = x / (1 + x) ** 2, 4 * x / ((1 + x) * (1 + 4 * x))
    need(sp.simplify(mid - sp.Rational(4, 3) * (1 / (1 + x) - 1 / (1 + 4 * x))) == 0, "4/3 identity")
    need(sp.factor(mid - lhs) == 3 * x / ((x + 1) ** 2 * (4 * x + 1)), "the inequality")
    # the constant 8 of (eq:pol): c_e1 = n1^2 <= 1, c_e2 = n2^2 <= 1, c_e1+e2 = 1 + q <= 2, so sum_v c_v^2 <= 6,
    # and 6 * 4/3 = 8; in fact sum_v c_v^2 = n1^4 + n2^4 + (n1+n2)^4 <= 9/2 on the circle
    cs = sp.cos(th) ** 4 + sp.sin(th) ** 4 + (sp.cos(th) + sp.sin(th)) ** 4
    s2 = sp.symbols("s2", real=True)          # s2 = sin(2 theta)
    need(sp.simplify(cs - (2 + 2 * sp.sin(2 * th) + sp.sin(2 * th) ** 2 / 2)) == 0, "sum c_v^2")
    mx = max((2 + 2 * s2 + s2 ** 2 / 2).subs(s2, v) for v in (-1, 1, -2))   # vertex at s2 = -2, outside
    need(mx == sp.Rational(9, 2), "max")
    need(mx <= 1 + 1 + 4 and 6 * sp.Rational(4, 3) == 8, "6 and 8")
    need(sp.Rational(1, 4) * 1 == sp.Rational(1, 4), "mu(alpha^2) <= 1/4 as alpha <= 1")
    return "symbolic; sum_v c_v^2 <= 9/2 <= 6, 6 * 4/3 = 8"


def shear_terms(geo, Lm, exact=True):
    """kappa_v, K(p,r) and the right side of (eq:pol) in a geometry; geo has mu and K."""
    if exact:
        q = lambda n: 2 * n[0] * n[1]
        n1s, n2s = (lambda n: n[0] ** 2), (lambda n: n[1] ** 2)
    else:
        q = lambda n1, n2: 2 * n1 * n2
        n1s, n2s = (lambda n1, n2: n1 ** 2), (lambda n1, n2: n2 ** 2)
    if exact:
        al = lambda n, LL=Lm: 1 / (1 + LL ** 2 * q(n) ** 2)
        al2 = lambda n: 1 / (1 + 4 * Lm ** 2 * q(n) ** 2)
        cv = {"e1": n1s, "e2": n2s, "e1+e2": lambda n: 1 + q(n)}
        kap = {k: geo.K(lambda n, c=c: c(n) * al(n), lambda n, c=c: c(n) * al(n))
               - geo.K(lambda n, c=c: c(n) * Lm * q(n) * al(n), lambda n, c=c: c(n) * Lm * q(n) * al(n)) for k, c in cv.items()}
        p = lambda n: n[0] ** 2 * al(n)
        r = lambda n: n[1] ** 2 * al(n)
        eta = 1 / (4 * Lm) + 1 / (16 * Lm ** 2) + 8 * geo.mu(lambda n: al(n) - al2(n))
        lhs = abs(2 * geo.K(p, r) - (kap["e1+e2"] - kap["e1"] - kap["e2"]))
        rhs_id = (2 * geo.K(al, lambda n: q(n) * al(n)) + geo.K(lambda n: q(n) * al(n), lambda n: q(n) * al(n))
                  - sum(sg * geo.K(lambda n, c=cv[k]: c(n) * Lm * q(n) * al(n), lambda n, c=cv[k]: c(n) * Lm * q(n) * al(n))
                        for k, sg in (("e1", -1), ("e2", -1), ("e1+e2", 1))))
        ident = (kap["e1+e2"] - kap["e1"] - kap["e2"] - 2 * geo.K(p, r)) - rhs_id
        return lhs, eta, ident, (p, r)
    al = lambda n1, n2, LL=Lm: 1 / (1 + LL ** 2 * q(n1, n2) ** 2)
    cv = {"e1": n1s, "e2": n2s, "e1+e2": lambda n1, n2: 1 + q(n1, n2)}
    kap = {k: geo.K(lambda a, b, c=c: c(a, b) * al(a, b), lambda a, b, c=c: c(a, b) * al(a, b))
           - geo.K(lambda a, b, c=c: c(a, b) * Lm * q(a, b) * al(a, b), lambda a, b, c=c: c(a, b) * Lm * q(a, b) * al(a, b))
           for k, c in cv.items()}
    p = lambda a, b: a ** 2 * al(a, b)
    r = lambda a, b: b ** 2 * al(a, b)
    eta = 1 / (4 * Lm) + 1 / (16 * Lm ** 2) + 8 * geo.mu(lambda a, b: al(a, b) - al(a, b, 2 * Lm))
    lhs = abs(2 * geo.K(p, r) - (kap["e1+e2"] - kap["e1"] - kap["e2"]))
    return lhs, eta, None, (p, r)


@check("P5.17", "(eq:pol) on random laminates (exact) and on the discretised cell; Re of m_iL; Phi(p_L, r_L) -> Phi(iota1, iota2) = 0 on the discretised cell",
       rows=[("Sec. 3, (eq:pol)", "|2K(p,r) - (kappa sum)| <= 1/(4L) + 1/(16 L^2) + 8 mu(alpha_L - alpha_2L)", r"\le\frac1{4\Lambda}+\frac1{16\Lambda^2}+8\,\mu(\alpha_\Lambda-\alpha_{2\Lambda})"),
             ("Sec. 3, proof of Thm thm:p5", "p_L, r_L >= 0, p_L + r_L = alpha_L <= 1", r"p_\Lambda,r_\Lambda\ge0,\quad p_\Lambda+r_\Lambda=\alpha_\Lambda\le1"),
             ("Sec. 3, proof of Thm thm:p5", "1/225 <= Phi_sq(p_L, r_L) + 7500 eta(L)", r"\le\Phi_\sq(p_\Lambda,r_\Lambda)+7500\,\eta(\Lambda)"),
             ("Sec. 3, proof of Thm thm:p5", "eta(L) = 1/(4L) + 1/(16L^2) + 8 mu_sq(alpha_L - alpha_2L)", r"\eta(\Lambda):=\frac1{4\Lambda}+\frac1{16\Lambda^2}+8\,\mu_\sq(\alpha_\Lambda-\alpha_{2\Lambda})"),
             ("Sec. 3, proof of Thm thm:p5", "Phi_sq(p_L, r_L) -> Phi_sq(iota1, iota2) = 0", r"$\Phi_\sq(p_\Lambda,r_\Lambda)\to\Phi_\sq(\iota_1,\iota_2)=0$")])
def shear_bound():
    rng = random.Random(SEED + 17)
    worst = 0.0
    for _ in range(80):
        lam = lm.random_laminate(rng, 1, 4)
        Lm = Fr(rng.choice([1, 2, 3, 5, 10, 40]), rng.choice([1, 2, 3]))
        lhs, eta, ident, (p, r) = shear_terms(lam, Lm)
        need(ident == 0, "the expansion identity")
        need(lhs <= eta, f"(eq:pol) fails: {float(lhs)} > {float(eta)}")
        need(all(p(n) >= 0 and r(n) >= 0 and p(n) + r(n) <= 1 for n in lam.normals), "p, r")
        # Re mu(m_iL) for v = e1 is mu(p_L), and Re K(m_iL, m_iL) is kappa_v
        m = lambda n: QC(n[0] ** 2) / QC(1, Lm * 2 * n[0] * n[1])
        need(lam.mu(m).re == lam.mu(p), "Re mu")
        al = lambda n: 1 / (1 + Lm ** 2 * (2 * n[0] * n[1]) ** 2)
        a_, b_ = (lambda n: n[0] ** 2 * al(n)), (lambda n: n[0] ** 2 * Lm * 2 * n[0] * n[1] * al(n))
        need(lam.K(m, m).re == lam.K(a_, a_) - lam.K(b_, b_), "Re K(m_iL, m_iL) = kappa_e1")
        worst = max(worst, float(lhs / eta))
    T = torus.Torus(torus.four_rectangles(25)[0])
    g = lambda n1, n2: (np.abs(n2) < 1e-12) * 1.0
    h = lambda n1, n2: (np.abs(n1) < 1e-12) * 1.0
    need(abs(Phi(T.f, T.mu(g), T.mu(h), T.K(g, h))) < 1e-10, "Phi(g,h) on the grid")
    seq = []
    for Lm in (1.0, 10.0, 100.0, 1000.0, 10000.0):
        lhs, eta, _, (p, r) = shear_terms(T, Lm, exact=False)
        need(lhs <= eta + 1e-12, "(eq:pol) on the grid")
        seq.append(Phi(T.f, T.mu(p), T.mu(r), T.K(p, r)))
    need(all(a >= b for a, b in zip(seq, seq[1:])) and seq[-1] < 1e-4, f"{seq}")
    return (f"80 random laminates exact, largest lhs/rhs = {worst:.3f}; on the 25x25 cell Phi(p_L, r_L) = "
            + ", ".join(f"{v:.2g}" for v in seq) + " at L = 1, 10, ..., 10^4")
