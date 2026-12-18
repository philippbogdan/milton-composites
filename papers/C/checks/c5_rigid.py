"""Section 5 (A rigid framework that blocks one stress)."""
import itertools
import math

import numpy as np
import sympy as sp

from common import check, close, require

R = sp.Rational
Jn = np.array([[0.0, -1.0], [1.0, 0.0]])


def square_vertices(i, j, th, t, n, h=1.0):
    x = h * (i * t + j * n)
    sg = (-1) ** (i + j)
    v1 = h * (t / 2 + sg * th * n)
    v2 = h * (n / 2 - sg * th * t)
    return x, [x + v1, x + v2, x - v1, x - v2]


def _clip(poly, a, b):
    """Sutherland-Hodgman: the part of poly on the left of the directed line a -> b."""
    out = []
    side = lambda p: (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
    for k in range(len(poly)):
        P, Q = poly[k], poly[(k + 1) % len(poly)]
        sP, sQ = side(P), side(Q)
        if sP >= 0:
            out.append(P)
        if sP * sQ < 0:
            out.append(P + (Q - P) * sP / (sP - sQ))
    return out


def _area(poly):
    if len(poly) < 3:
        return 0.0
    x = np.array(poly)
    return 0.5 * abs(np.dot(x[:, 0], np.roll(x[:, 1], -1)) - np.dot(x[:, 1], np.roll(x[:, 0], -1)))


def _ccw(poly):
    x = np.array(poly)
    s = np.dot(x[:, 0], np.roll(x[:, 1], -1)) - np.dot(x[:, 1], np.roll(x[:, 0], -1))
    return poly if s > 0 else poly[::-1]


def _overlap(P, Q):
    P, Q = _ccw(P), _ccw(Q)
    out = P
    for k in range(len(Q)):
        out = _clip(out, Q[k], Q[(k + 1) % len(Q)])
        if not out:
            return 0.0
    return _area(out)


def _seg_dist(P, A, B):
    AB = B - A
    s = np.clip(np.dot(P - A, AB) / np.dot(AB, AB), 0, 1)
    return float(np.linalg.norm(P - A - s * AB))


def _poly_dist(P, Q):
    """Distance between two convex polygons that do not overlap: the least vertex to edge distance."""
    d = math.inf
    for X, Y in ((P, Q), (Q, P)):
        for v in X:
            for k in range(len(Y)):
                d = min(d, _seg_dist(v, Y[k], Y[(k + 1) % len(Y)]))
    return d


def _rect(a, b, w):
    """The rectangle of half-width w about the segment from a to b."""
    u = (b - a) / np.linalg.norm(b - a)
    nrm = Jn @ u * w
    return [a - nrm, b - nrm, b + nrm, a + nrm]


@check("s5_squares", "planar framework: each Q_ij is a square with one vertex on each side of its box; neighbours share that vertex; squares touch at corners and nowhere else (polygon clipping, random theta)")
def _():
    rng = np.random.default_rng(501)
    for _ in range(10):
        th = rng.uniform(0.02, 0.48) * rng.choice([-1, 1])
        ang = rng.uniform(0, 2 * np.pi)
        t = np.array([math.cos(ang), math.sin(ang)]); n = Jn @ t
        c, k = 2, 10
        sq = {(i, j): square_vertices(i, j, th, t, n) for i in range(c, k - c + 1) for j in (0, 1)}
        for (i, j), (x, V) in sq.items():
            E = [V[(q + 1) % 4] - V[q] for q in range(4)]
            require(np.allclose([np.dot(E[q], E[(q + 1) % 4]) for q in range(4)], 0) and np.allclose([np.linalg.norm(e) for e in E], np.linalg.norm(E[0])), "square")
            require(all(-2 < np.dot(vv, n) < 2 for vv in V), "within 2h of the axis")
            loc = sorted([(round(float(np.dot(v - x, t)), 12), round(float(np.dot(v - x, n)), 12)) for v in V])
            on = [abs(abs(a) - 0.5) < 1e-12 or abs(abs(b) - 0.5) < 1e-12 for a, b in loc]
            require(all(on), "vertex on each side of the box")
        keys = list(sq)
        for A, B in itertools.combinations(keys, 2):
            ov = _overlap(sq[A][1], sq[B][1])
            require(ov < 1e-12, f"overlap {A} {B}: {ov}")
            shared = [p for p in sq[A][1] for q in sq[B][1] if np.linalg.norm(p - q) < 1e-12]
            adj = abs(A[0] - B[0]) + abs(A[1] - B[1]) == 1
            require(len(shared) == (1 if adj else 0), f"contacts {A} {B}")
            if adj:
                P = shared[0]
                require(np.dot(sq[A][0] - P, sq[B][0] - P) < 0, "bisectors of the two sectors make an obtuse angle")
            if not adj:
                dmin = min(np.linalg.norm(p - q) for p in sq[A][1] for q in sq[B][1])
                require(dmin > 1e-3 or abs(A[0] - B[0]) > 1, "non-neighbours apart")
    return "10 random theta"


@check("s5_arm", "planar framework: the arm of half-width h/16 from the hub at 0 to the centre of Q_nu0 overlaps Q_nu0 and no other square of the link, and likewise the arm from the hub at a to Q_(k-nu)0; the square of side h about each hub meets its arm and no square of the link (polygon clipping, random theta, nu = 2, 4)")
def _():
    rng = np.random.default_rng(502)
    for nu in (2, 4):
        for _ in range(6):
            th = rng.uniform(0.02, 0.48) * rng.choice([-1, 1])
            t = np.array([1.0, 0.0]); n = Jn @ t
            k = 16
            sq = {(i, j): square_vertices(i, j, th, t, n)[1] for i in range(nu, k - nu + 1) for j in (0, 1)}
            w = 1.0 / 16
            arms = {(nu, 0): [np.array(p) for p in [(0.0, -w), (float(nu), -w), (float(nu), w), (0.0, w)]],
                    (k - nu, 0): [np.array(p) for p in [(float(k - nu), -w), (float(k), -w), (float(k), w), (float(k - nu), w)]]}
            hubs = {(nu, 0): [np.array(p) for p in [(-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5)]],
                    (k - nu, 0): [np.array(p) for p in [(k - 0.5, -0.5), (k + 0.5, -0.5), (k + 0.5, 0.5), (k - 0.5, 0.5)]]}
            for weld, arm in arms.items():
                require(_overlap(arm, hubs[weld]) > 1e-3, "the arm leaves its hub square")
                for key, V in sq.items():
                    ov = _overlap(arm, V)
                    if key == weld:
                        require(ov > 1e-3, f"arm does not reach its square {key}")
                    else:
                        require(ov < 1e-12, f"arm overlaps the square {key}: {ov}")
                    require(_overlap(hubs[weld], V) < 1e-12 and _poly_dist(hubs[weld], V) > 0.2, f"the hub square meets the square {key}")
    return "12 random theta"


@check("s5_contact_cycle", "the four contacts around a box corner are at (1/2, s th), (1+s th, 1/2), (1/2, 1-s th), (-s th, 1/2), a parallelogram d1, d2, -d1, -d2 with det(d1,d2) = 2(1/4 - th^2) != 0; the cycle gives (w2-w4)Jd1 + (w3-w1)Jd2 = 0")
def _():
    th = sp.symbols("theta", real=True)
    out = []
    for sg in (1, -1):
        t, n = sp.Matrix([1, 0]), sp.Matrix([0, 1])
        J = sp.Matrix([[0, -1], [1, 0]])

        def verts(i, j):
            s = sg * (-1) ** (i + j)
            x = i * t + j * n
            v1 = t / 2 + s * th * n
            v2 = n / 2 - s * th * t
            return x, [x + v1, x + v2, x - v1, x - v2]
        cyc = [(0, 0), (1, 0), (1, 1), (0, 1)]
        P = []
        for q in range(4):
            A, B = verts(*cyc[q]), verts(*cyc[(q + 1) % 4])
            sh = [p for p in A[1] for r in B[1] if sp.simplify(p - r) == sp.zeros(2, 1)]
            require(len(sh) == 1, "one shared vertex")
            P.append(sp.simplify(sh[0]))
        want = [sp.Matrix([R(1, 2), sg * th]), sp.Matrix([1 + sg * th, R(1, 2)]), sp.Matrix([R(1, 2), 1 - sg * th]), sp.Matrix([-sg * th, R(1, 2)])]
        require(all(sp.simplify(a - b) == sp.zeros(2, 1) for a, b in zip(P, want)), "contact offsets")
        d = [P[(q + 1) % 4] - P[q] for q in range(4)]
        require(sp.simplify(d[2] + d[0]) == sp.zeros(2, 1) and sp.simplify(d[3] + d[1]) == sp.zeros(2, 1), "parallelogram")
        require(sp.simplify(sp.Matrix.hstack(d[0], d[1]).det() - 2 * (R(1, 4) - th ** 2)) == 0, "determinant")
        # contact conditions u_A(P) = u_B(P) with u_q(x) = a_q + w_q J x; sum around the cycle
        w = sp.symbols("w1:5")
        tot = sum((w[(q + 1) % 4] * J * d[q] for q in range(4)), sp.zeros(2, 1))
        want = (w[1] - w[3]) * J * d[0] + (w[2] - w[0]) * J * d[1]
        require(sp.simplify(tot - want) == sp.zeros(2, 1), "cycle identity")
        # and the cycle sum follows from the four contact conditions
        a = [sp.Matrix(sp.symbols(f"a{q}x a{q}y")) for q in range(4)]
        u = lambda q, x: a[q] + w[q] * J * x
        conds = [u(q, P[q]) - u((q + 1) % 4, P[q]) for q in range(4)]
        S = sum((u((q + 1) % 4, P[(q + 1) % 4]) - u((q + 1) % 4, P[q]) for q in range(4)), sp.zeros(2, 1))
        require(sp.simplify(S - tot) == sp.zeros(2, 1), "brackets")
        require(sp.simplify(S - sum(conds, sp.zeros(2, 1))) == sp.zeros(2, 1), "the cycle sum is the sum of the contact conditions")
        out.append(sg)
    return "sigma = +1, -1"


@check("s5_contact_energy", "contacts: variation 2 delta on a circle of radius rho gives int |grad u|^2 >= (2 delta)^2/(2 pi rho) = 2 delta^2/(pi rho), whose integral in rho diverges")
def _():
    dl, rho, e0 = sp.symbols("delta rho epsilon", positive=True)
    require(sp.simplify((2 * dl) ** 2 / (2 * sp.pi * rho) - 2 * dl ** 2 / (sp.pi * rho)) == 0, "Cauchy-Schwarz constant")
    a = sp.symbols("a", positive=True)
    I = sp.integrate(2 * dl ** 2 / (sp.pi * rho), (rho, a, e0))
    require(sp.limit(I, a, 0, "+") == sp.oo, "divergence")
    return "ok"


@check("s5_centre_velocities", "(5.1): with spins wbar + s*varpi, the contact of neighbours with centres x and x + h d (d = t or n) gives v(x+hd) - v(x) = h (wbar J - 2 theta varpi Id) d, for both signs s")
def _():
    th, wb, vp, h = sp.symbols("theta wbar varpi h", real=True)
    J = sp.Matrix([[0, -1], [1, 0]])
    t, n = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    for s in (1, -1):
        # horizontal: contact at x + h(t/2 + s th n); vertical: at x + h(n/2 - s th t)
        for dvec, P in ((t, h * (t / 2 + s * th * n)), (n, h * (n / 2 - s * th * t))):
            jump = (wb + s * vp) * J * P - (wb - s * vp) * J * (P - h * dvec)
            require(sp.simplify(jump - h * (wb * J - 2 * th * vp * sp.eye(2)) * dvec) == sp.zeros(2, 1), "(5.1)")
    return "ok"


def link_system(k, c, th, t, extra_links=()):
    """Unknown motions of all squares of the links, of the hub (v0, w) and the mean strain H; contact and weld equations.
    links: list of (generator a, theta). Contacts are the vertices actually shared by neighbouring squares."""
    links = [(k * t, th)] + list(extra_links)
    rows = []
    idx = {}
    nvar = 0
    for li, (a, thl) in enumerate(links):
        tl = a / np.linalg.norm(a); nl = Jn @ tl
        for i in range(c, k - c + 1):
            for j in (0, 1):
                idx[(li, i, j)] = nvar; nvar += 3
    iv0, iw, iH = nvar, nvar + 2, nvar + 3
    nvar += 6
    Hcols = lambda x: np.array([[x[0], x[1], 0.0], [0.0, x[0], x[1]]])  # H x for H = (H11, H12, H22)

    def eq(coefs, rhs_dim=2):
        rows.extend(coefs)
    for li, (a, thl) in enumerate(links):
        tl = a / np.linalg.norm(a); nl = Jn @ tl
        sq = {(i, j): square_vertices(i, j, thl, tl, nl) for i in range(c, k - c + 1) for j in (0, 1)}
        for A, B in itertools.combinations(sq, 2):
            sh = [p for p in sq[A][1] for q in sq[B][1] if np.linalg.norm(p - q) < 1e-10]
            if not sh:
                continue
            P = sh[0]
            for comp in range(2):
                r = np.zeros(nvar)
                for key, sgn in ((A, 1), (B, -1)):
                    o = idx[(li,) + key]
                    x = sq[key][0]
                    r[o + comp] += sgn
                    r[o + 2] += sgn * (Jn @ (P - x))[comp]
                rows.append(r)
        # welds
        for (i, hubshift) in ((c, False), (k - c, True)):
            o = idx[(li, i, 0)]
            x = sq[(i, 0)][0]
            for comp in range(2):
                r = np.zeros(nvar)
                r[o + comp] = 1
                r[iv0 + comp] = -1
                xx = x - a if hubshift else x
                r[iw] = -(Jn @ xx)[comp]
                if hubshift:
                    r[iH:iH + 3] = -Hcols(a)[comp]
                rows.append(r)
            r = np.zeros(nvar); r[o + 2] = 1; r[iw] = -1; rows.append(r)
    A = np.array(rows)
    _, s, Vt = np.linalg.svd(A)
    null = Vt[int(np.sum(s > 1e-9 * s[0])):].T
    return null, iw, iH


@check("s5_link_solver", "a link of squares welded to two hubs, solved as a linear system of all contacts: the admissible (H, w) form exactly the hyperplane n.Ht - beta t.Ht = w with beta = 1/(2 theta), |beta| > 1 (5.2)")
def _():
    rng = np.random.default_rng(502)
    for _ in range(8):
        th = rng.uniform(0.03, 0.47) * rng.choice([-1, 1])
        ang = rng.uniform(0, 2 * np.pi)
        t = np.array([math.cos(ang), math.sin(ang)]); n = Jn @ t
        k, c = int(rng.choice([8, 10, 14])), 2
        null, iw, iH = link_system(k, c, th, t)
        proj = null[[iH, iH + 1, iH + 2, iw]].T  # rows: (H11, H12, H22, w)
        require(np.linalg.matrix_rank(proj, 1e-9) == 3, "a hyperplane of (H, w)")
        beta = 1 / (2 * th)
        require(abs(beta) > 1, "|beta| > 1")
        for v in proj:
            Hm = np.array([[v[0], v[1]], [v[1], v[2]]])
            close(n @ Hm @ t - beta * t @ Hm @ t - v[3], 0, 1e-9, "(5.2)")
    return "8 random links"


@check("s5_link_sum", "summing (5.1) along the row: Ha - 2 nu h w Jt = (k-2nu)h((w - varpi)Jt - 2 theta varpi t) is Ht - w n = -(1 - 2nu/k) varpi (n + 2 theta t); its components give (5.2); the welded squares (nu, 0) and (k-nu, 0) have sign +1")
def _():
    th, w, vp, h, k, c = sp.symbols("theta omega varpi h k c", real=True)
    H = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"H{min(i,j)}{max(i,j)}"))
    J = sp.Matrix([[0, -1], [1, 0]])
    t, n = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    a = k * h * t
    lhs = H * a - 2 * c * h * w * J * t - (k - 2 * c) * h * ((w - vp) * J * t - 2 * th * vp * t)
    second = H * t - w * n + (1 - 2 * c / k) * vp * (n + 2 * th * t)
    require(sp.simplify(lhs / (k * h) - second) == sp.zeros(2, 1), "equivalence")
    vsol = sp.solve(second[0], vp)[0]  # the t component fixes varpi
    rest = sp.simplify(second[1].subs(vp, vsol))
    # rest = 0 is n.Ht - w - t.Ht/(2 theta) = 0
    require(sp.simplify(rest - ((n.T * H * t)[0] - w - (t.T * H * t)[0] / (2 * th))) == 0, "(5.2)")
    for cc in (2, 4, 6):
        for kk in (10, 12, 20):
            require((-1) ** (cc + 0) == 1 and (-1) ** (kk - cc) == 1, "signs of the welded squares")
    return "ok"


@check("s5_link_correction", "the small correction: (wbar J - 2 theta varpi Id - H)t = -(2nu/k) varpi (n + 2 theta t), given the link identity")
def _():
    th, w, vp, k, c = sp.symbols("theta omega varpi k c", real=True)
    J = sp.Matrix([[0, -1], [1, 0]])
    t, n = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    Ht = w * n - (1 - 2 * c / k) * vp * (n + 2 * th * t)
    wb = w - vp
    lhs = wb * J * t - 2 * th * vp * t - Ht
    require(sp.simplify(lhs + 2 * c / k * vp * (n + 2 * th * t)) == sp.zeros(2, 1), "identity")
    return "ok"


def _g_coeffs(e, t1, t2):
    S = np.stack([t1, t2], 1)
    return np.linalg.inv(S) @ e @ np.linalg.inv(S).T


@check("s5_two_links", "two links with t_2 = c t_1 + s J t_1 (t_2 is t_1 turned anticlockwise through vartheta): Jt1 = (t2 - c t1)/s, Jt2 = (c t2 - t1)/s, and the difference of the left sides of (5.2) is e:H/(s g12) for the printed beta_1, beta_2 (symbolic); with t_2 turned clockwise these fail; the rank two recipe t_2 = sin(phi) t_1 + cos(phi) J t_1 gives vartheta = pi/2 - phi, g12 small and not zero, g11, g22 near the eigenvalues and |beta| large; the rank one recipe (angles -vartheta/2, vartheta/2 from v, anticlockwise, both signs of e) gives equal g and |beta| = (1+c)/s > 1; solved as one linear system with a common hub, the admissible H are exactly those with e:H = 0, and not with the other orientation")
def _():
    v = sp.symbols("vartheta", positive=True)
    cth, sth = sp.cos(v), sp.sin(v)
    J = sp.Matrix([[0, -1], [1, 0]])
    H = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"H{min(i,j)}{max(i,j)}"))
    g11, g12, g22 = sp.symbols("g11 g12 g22", real=True)
    b1 = -(cth + g11 / g12) / sth
    b2 = (cth + g22 / g12) / sth
    left = lambda t, b: ((J * t).T * H * t)[0] - b * (t.T * H * t)[0]
    t1 = sp.Matrix([1, 0])
    residual = {}
    for name, t2 in (("anticlockwise", cth * t1 + sth * J * t1), ("clockwise", cth * t1 - sth * J * t1)):
        e = g11 * t1 * t1.T + g12 * (t1 * t2.T + t2 * t1.T) + g22 * t2 * t2.T
        eH = sum(e[i, j] * H[i, j] for i in range(2) for j in range(2))
        jt = sp.simplify(J * t1 - (t2 - cth * t1) / sth) == sp.zeros(2, 1) and sp.simplify(J * t2 - (cth * t2 - t1) / sth) == sp.zeros(2, 1)
        form = (2 * (t1.T * H * t2)[0] - (cth + sth * b1) * (t1.T * H * t1)[0] - (cth - sth * b2) * (t2.T * H * t2)[0]) / sth
        residual[name] = (jt, sp.simplify(left(t1, b1) - left(t2, b2) - eH / (sth * g12)) == 0, sp.simplify(left(t1, b1) - left(t2, b2) - form) == 0)
    require(residual["anticlockwise"] == (True, True, True), f"anticlockwise: {residual['anticlockwise']}")
    require(residual["clockwise"] == (False, False, False), f"the clockwise orientation should fail: {residual['clockwise']}")
    rng = np.random.default_rng(503)
    rot = lambda a: np.array([[math.cos(a), -math.sin(a)], [math.sin(a), math.cos(a)]])
    cr = lambda a, b: float(a[0] * b[1] - a[1] * b[0])
    k, c = 12, 2
    out = []
    cases = [("two", phi) for phi in (0.05, -0.05, 0.02, -0.08, 0.1)] + [("one", sg) for sg in (1, -1, 1, -1)]
    for kind, par in cases:
        if kind == "two":  # rank two: t1 a unit eigenvector, t2 = sin(phi) t1 + cos(phi) J t1
            lam = rng.uniform(0.3, 2, 2) * rng.choice([-1, 1], 2)
            ang = rng.uniform(0, np.pi)
            u1 = np.array([math.cos(ang), math.sin(ang)]); u2 = Jn @ u1
            e_ = lam[0] * np.outer(u1, u1) + lam[1] * np.outer(u2, u2)
            phi = par
            tt1, tt2 = u1, math.sin(phi) * u1 + math.cos(phi) * (Jn @ u1)
        else:  # e = +-vv^T, t1 and t2 at the angles -vartheta/2 and vartheta/2 from v, measured anticlockwise
            ang = rng.uniform(0, np.pi)
            vv = np.array([math.cos(ang), math.sin(ang)])
            e_ = par * np.outer(vv, vv)
            vt = rng.uniform(0.2, 1.5)
            tt1, tt2 = rot(-vt / 2) @ vv, rot(vt / 2) @ vv
        cc = float(tt1 @ tt2); ss = cr(tt1, tt2)
        theta = math.atan2(ss, cc)
        require(0 < theta < np.pi, "t2 is t1 turned anticlockwise through 0 < vartheta < pi")
        close(tt2, cc * tt1 + ss * (Jn @ tt1), 1e-14, "t2 = c t1 + s J t1")
        G = _g_coeffs(e_, tt1, tt2)
        B1 = -(cc + G[0, 0] / G[0, 1]) / ss
        B2 = (cc + G[1, 1] / G[0, 1]) / ss
        require(abs(G[0, 1]) > 1e-9 and abs(B1) > 1 and abs(B2) > 1, f"choice of directions: {B1}, {B2}")
        if kind == "two":
            close(theta, np.pi / 2 - phi, 1e-12, "vartheta = pi/2 - phi")
            close([G[0, 0], G[1, 1]], lam, 3 * abs(phi), "g11, g22 near the eigenvalues")
            require(abs(G[0, 1]) < 2 * abs(phi) * max(abs(lam)) and min(abs(B1), abs(B2)) > 0.1 / abs(phi), "g12 small, |beta| large")
        else:
            close([G[0, 0], G[1, 1]], [G[0, 1], G[0, 1]], 1e-12, "equal g")
            close([abs(B1), abs(B2)], [(1 + cc) / ss] * 2, 1e-10, "(1+c)/s")
        null, iw, iH = link_system(k, c, 1 / (2 * B1), tt1, extra_links=[(k * tt2, 1 / (2 * B2))])
        Hs = null[[iH, iH + 1, iH + 2]].T
        require(np.linalg.matrix_rank(Hs, 1e-9) == 2, "a plane of H")
        for hv in Hs:
            Hm = np.array([[hv[0], hv[1]], [hv[1], hv[2]]])
            close(np.sum(Hm * e_), 0, 1e-9, "e:H = 0")
        # the other orientation: t2 turned clockwise through the same angle, with the same printed betas
        tw = cc * tt1 - ss * (Jn @ tt1)
        e_w = G[0, 0] * np.outer(tt1, tt1) + G[0, 1] * (np.outer(tt1, tw) + np.outer(tw, tt1)) + G[1, 1] * np.outer(tw, tw)
        null, iw, iH = link_system(k, c, 1 / (2 * B1), tt1, extra_links=[(k * tw, 1 / (2 * B2))])
        Hs = null[[iH, iH + 1, iH + 2]].T
        worst = max(abs(np.sum(np.array([[hv[0], hv[1]], [hv[1], hv[2]]]) * e_w)) / np.linalg.norm(hv) for hv in Hs)
        require(worst > 1e-3, "the clockwise orientation should not give e:H = 0")
        out.append(worst)
    return f"5 rank-two loads, 4 rank-one loads; clockwise orientation: max |e:H|/|H| >= {min(out):.3f}"


def _framework(t1, t2, l1, l2, th1, th2, nu, k):
    """The planar framework Z of two links near one period: pieces of the period at 0 and their translates by
    u a1 + v a2 (|u|, |v| <= 1). A piece is a list of convex polygons. The hub is the square of side h (the larger
    mesh) about its lattice point, sides along t1, with its four arms of half-width h_i/16."""
    links = [(t1, l1, th1), (t2, l2, th2)]
    hs = [l1 / k, l2 / k]
    h = max(hs)
    R2 = np.stack([t1, Jn @ t1], 1)
    hub = [[R2 @ np.array(p) * h for p in ((-0.5, -0.5), (0.5, -0.5), (0.5, 0.5), (-0.5, 0.5))]]
    for (t, l, th), hi in zip(links, hs):
        hub.append(_rect(np.zeros(2), nu * hi * t, hi / 16))
        hub.append(_rect(-nu * hi * t, np.zeros(2), hi / 16))
    base = [(("hub",), hub)]
    for li, ((t, l, th), hi) in enumerate(zip(links, hs)):
        n = Jn @ t
        for i in range(nu, k - nu + 1):
            for j in (0, 1):
                base.append((("sq", li, i, j), [square_vertices(i, j, th, t, n, hi)[1]]))
    a = [l1 * t1, l2 * t2]
    pieces = []
    for u in (-1, 0, 1):
        for v in (-1, 0, 1):
            sh = u * a[0] + v * a[1]
            for key, polys in base:
                pieces.append((key, (u, v), [[p + sh for p in P] for P in polys]))
    return pieces, h, a


def _allowed(A, B, k, nu):
    """Contacts that belong to the framework: corners of neighbouring squares of one link, and the welds."""
    (ka, ra), (kb, rb) = A, B
    if ka[0] == "sq" and kb[0] == "sq":
        return ka[1] == kb[1] and ra == rb and abs(ka[2] - kb[2]) + abs(ka[3] - kb[3]) == 1
    if ka[0] == "sq":
        (ka, ra), (kb, rb) = (kb, rb), (ka, ra)
    if ka[0] == "hub" and kb[0] == "sq" and kb[3] == 0:
        d = np.array(ra) - np.array(rb)
        e = np.eye(2, dtype=int)[kb[1]]
        return (kb[2] == nu and tuple(d) == (0, 0)) or (kb[2] == k - nu and tuple(d) == tuple(e))
    return False


def _framework_gap(t1, t2, l1, l2, th1, th2, nu, k):
    """Least distance, in units of h, between pieces of the framework that should not touch (negative: an overlap)."""
    pieces, h, a = _framework(t1, t2, l1, l2, th1, th2, nu, k)
    cen = np.array([np.mean([p for P in ps for p in P], 0) for _, _, ps in pieces])
    rad = np.array([max(np.linalg.norm(p - c) for P in ps for p in P) for (_, _, ps), c in zip(pieces, cen)])
    home = [q for q, (_, r, _) in enumerate(pieces) if r == (0, 0)]
    best = math.inf
    for q in home:
        dist = np.linalg.norm(cen - cen[q], axis=1) - rad - rad[q]
        for q2 in np.where(dist < 2 * h)[0]:
            if q2 == q or (q2 in home and q2 < q):
                continue
            A, B = pieces[q], pieces[q2]
            if _allowed((A[0], A[1]), (B[0], B[1]), k, nu):
                continue
            ov = max(_overlap(P, Q) for P in A[2] for Q in B[2])
            if ov > 1e-14 * h * h:
                return -ov / h ** 2
            best = min(best, min(_poly_dist(P, Q) for P in A[2] for Q in B[2]) / h)
    return best


@check("s5_framework", "planar framework of two links: with the hub the square of side h, the larger of the two meshes, about each lattice point, and nu chosen in terms of |a1|/|a2| and vartheta, pieces of Z meet only at the corner contacts and at the welds, for k and 2k; pieces that do not touch are at least c h apart with the same c (polygon clipping over a period and its neighbours)")
def _():
    rng = np.random.default_rng(505)
    rot = lambda a: np.array([[math.cos(a), -math.sin(a)], [math.sin(a), math.cos(a)]])
    out = []
    cases = [("two", 0.1, 1.0, 1.0), ("two", -0.2, 1.0, 0.25), ("one", 0.4, 1.0, 1.0), ("one", 1.3, 3.0, 1.0)]
    for kind, par, l1, l2 in cases:
        ang = rng.uniform(0, 2 * np.pi)
        u1 = np.array([math.cos(ang), math.sin(ang)])
        if kind == "two":
            lam = rng.uniform(0.3, 2, 2) * rng.choice([-1, 1], 2)
            e_ = lam[0] * np.outer(u1, u1) + lam[1] * np.outer(Jn @ u1, Jn @ u1)
            t1, t2 = u1, math.sin(par) * u1 + math.cos(par) * (Jn @ u1)
        else:
            e_ = np.outer(u1, u1)
            t1, t2 = rot(-par / 2) @ u1, rot(par / 2) @ u1
        G = _g_coeffs(e_, t1, t2)
        cc, ss = float(t1 @ t2), float(t1[0] * t2[1] - t1[1] * t2[0])
        th1 = 1 / (2 * (-(cc + G[0, 0] / G[0, 1]) / ss))
        th2 = 1 / (2 * ((cc + G[1, 1] / G[0, 1]) / ss))
        k = 48
        nu = next(nu for nu in range(2, 21, 2) if _framework_gap(t1, t2, l1, l2, th1, th2, nu, k) > 0)
        c1 = _framework_gap(t1, t2, l1, l2, th1, th2, nu, k)
        c2 = _framework_gap(t1, t2, l1, l2, th1, th2, nu, 2 * k)
        require(c2 > 0, f"nu = {nu} works for k = {k} and not for k = {2 * k}")
        require(c2 >= c1 * (1 - 1e-9), f"the least gap / h shrinks with k: {c1} then {c2}")
        out.append(f"nu = {nu}, c = {c1:.3f}")
    return "; ".join(out)


@check("s5_four_bars", "(5.3): sum d_i q_i^T = e; det(q_i x d_i, i <= 3) = lambda (g23 - lambda)(g12 - g13) times a nonzero constant; sum q_i x d_i = 0; the four bar equations are solvable exactly when e:H = 0, uniquely; the printed choice of u1, u2 = u3 + v, u3 is a basis with u1.e(u2 - u3) != 0")
def _():
    lam = sp.symbols("lambda", real=True)
    gs = sp.symbols("g11 g12 g13 g22 g23 g33", real=True)
    G = sp.Matrix([[gs[0], gs[1], gs[2]], [gs[1], gs[3], gs[4]], [gs[2], gs[4], gs[5]]])
    E = sp.eye(3)
    b = [E[:, i] for i in range(3)]
    q = b + [b[0] + b[1] + b[2]]
    d = [sum((G[j, i] * b[j] for j in range(3)), sp.zeros(3, 1)) - lam * (b[1] + b[2]) for i in range(3)] + [lam * (b[1] + b[2])]
    require(sp.simplify(sum((d[i] * q[i].T for i in range(4)), sp.zeros(3, 3)) - G) == sp.zeros(3, 3), "sum d q^T = e")
    X = [q[i].cross(d[i]) for i in range(4)]
    require(sp.simplify(sum(X, sp.zeros(3, 1))) == sp.zeros(3, 1), "sum of q x d")
    det = sp.factor(sp.Matrix.hstack(*X[:3]).det())
    require(sp.simplify(det - lam * (gs[4] - lam) * (gs[1] - gs[2])) == 0, f"determinant {det}")
    # a general basis: numerically, det / (lambda (g23 - lambda)(g12 - g13)) depends on the basis only
    rng = np.random.default_rng(504)
    for _ in range(5):
        U = rng.normal(size=(3, 3))  # columns u_i
        Bd = np.linalg.inv(U).T  # columns b_i, the dual basis
        ratios = []
        for _ in range(4):
            e = rng.normal(size=(3, 3)); e = e + e.T
            g = U.T @ e @ U
            close(sum(g[i, j] * np.outer(Bd[:, i], Bd[:, j]) for i in range(3) for j in range(3)), e, 1e-10, "e = sum g b b^T")
            l = rng.normal()
            qq = [Bd[:, 0], Bd[:, 1], Bd[:, 2], Bd.sum(1)]
            dd = [sum(g[j, i] * Bd[:, j] for j in range(3)) - l * (Bd[:, 1] + Bd[:, 2]) for i in range(3)] + [l * (Bd[:, 1] + Bd[:, 2])]
            close(sum(np.outer(dd[i], qq[i]) for i in range(4)), e, 1e-10, "sum d q^T")
            Xn = np.array([np.cross(qq[i], dd[i]) for i in range(4)])
            close(Xn.sum(0), 0, 1e-10, "sum q x d")
            ratios.append(np.linalg.det(Xn[:3]) / (l * (g[1, 2] - l) * (g[0, 1] - g[0, 2])))
            for _ in range(4):
                Hm = rng.normal(size=(3, 3)); Hm = Hm + Hm.T
                for on in (False, True):
                    if on:
                        Hm = Hm - np.sum(Hm * e) / np.sum(e * e) * e
                    rhs = np.array([dd[i] @ Hm @ qq[i] for i in range(4)])  # (d (x) q):H
                    sol, res, rk, _ = np.linalg.lstsq(Xn, rhs, rcond=None)
                    resid = np.linalg.norm(Xn @ sol - rhs)
                    require(rk == 3, "unique")
                    require((resid < 1e-9) == on, f"solvable iff e:H = 0 (resid {resid:.2e}, e:H = {np.sum(Hm*e):.2e})")
        close(np.array(ratios) / ratios[0], 1, 1e-9, "constant factor")
        close(ratios[0], np.linalg.det(Bd) ** 2, 1e-9 * abs(ratios[0]), "factor det(b)^2")
    # the choice of the basis: independent u1, v with u1.ev != 0, u3 outside their plane, u2 = u3 + v
    loads = [np.diag([1.0, 0, 0]), np.eye(3), np.diag([1.0, -1.0, 0]), np.diag([0, 0, -2.0])] + [(lambda A: A + A.T)(rng.normal(size=(3, 3))) for _ in range(6)]
    for e in loads:
        while True:
            u1, vv, u3 = rng.normal(size=(3, 3))
            if np.linalg.norm(e @ u1) > 1e-3 and abs(u1 @ e @ vv) > 1e-3 and abs(np.linalg.det(np.stack([u1, vv, u3]))) > 1e-3:
                break
        u2 = u3 + vv
        U = np.stack([u1, u2, u3], 1)
        require(abs(np.linalg.det(U)) > 1e-6, "a basis")
        g = U.T @ e @ U
        close(g[0, 1] - g[0, 2], u1 @ e @ vv, 1e-12, "g12 - g13 = u1.e(u2 - u3) = u1.ev")
        require(abs(g[0, 1] - g[0, 2]) > 1e-6, "u1.e(u2 - u3) != 0")
    return "ok; the basis recipe works for rank one, rank two, rank three and random loads"


@check("s5_bar_condition", "the bar condition: the ends differ by (H - W)q_i + W d_i' with W x = varpi x x, and d_i.(H - W)q_i = 0 is (d_i (x) q_i):H = varpi.(q_i x d_i)")
def _():
    vp = sp.Matrix(sp.symbols("p1:4", real=True))
    q = sp.Matrix(sp.symbols("q1:4", real=True))
    d = sp.Matrix(sp.symbols("d1:4", real=True))
    x = sp.Matrix(sp.symbols("x1:4", real=True))
    v0 = sp.Matrix(sp.symbols("v1:4", real=True))
    s = sp.symbols("s", real=True)
    H = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"H{min(i,j)}{max(i,j)}"))
    Wm = lambda y: vp.cross(y)
    y = x + s * d  # the other end of the bar, along d
    diff = (v0 + H * q + Wm(y - q)) - (v0 + Wm(x))
    require(sp.simplify(diff - (H * q - Wm(q) + Wm(s * d))) == sp.zeros(3, 1), "end velocities")
    require(sp.simplify((d.T * Wm(s * d))[0]) == 0, "W d' is orthogonal to d")
    lhs = (d.T * (H * q - Wm(q)))[0]
    require(sp.simplify(lhs - ((d.T * H * q)[0] - (vp.T * q.cross(d))[0])) == 0, "identity")
    return "ok"


@check("s5_cap_gap", "spatial contacts: the gap g(s) = 2(r - sqrt(r^2 - s^2)) is s^2/r + O(s^4), s^2/r <= g <= 2 s^2/r; int delta^2/(4g) 2 pi s ds diverges; the interpolation has squared gradient integrable against g s ds; the log cutoff costs 2/|log r|")
def _():
    s, r, a = sp.symbols("varsigma r a", positive=True)
    g = 2 * (r - sp.sqrt(r ** 2 - s ** 2))
    ser = sp.series(g, s, 0, 5).removeO()
    require(sp.simplify(ser - (s ** 2 / r + s ** 4 / (4 * r ** 3))) == 0, f"series {ser}")
    for rv in (0.1, 1.0, 3.0):
        ss = np.linspace(1e-3 * rv, rv, 2001)
        gg = 2 * (rv - np.sqrt(rv ** 2 - ss ** 2))
        require(np.all(gg >= ss ** 2 / rv * (1 - 1e-12)) and np.all(gg <= 2 * ss ** 2 / rv * (1 + 1e-12)), "bounds")
    dl = sp.symbols("delta", positive=True)
    I = sp.integrate((dl ** 2 / 4) / (s ** 2 / r) * 2 * sp.pi * s, (s, a, r / 2))  # with g <= 2 s^2/r the integrand is even larger
    require(sp.limit(I, a, 0, "+") == sp.oo, "divergence")
    # interpolation: (r0/s)^2 * g(s) * s <= (r0/s)^2 * 2 s^2/r0 * s = 2 r0 s
    r0 = sp.symbols("r0", positive=True)
    require(sp.simplify((r0 / s) ** 2 * 2 * s ** 2 / r0 * s - 2 * r0 * s) == 0, "integrable")
    rr = sp.symbols("rr", positive=True)
    zeta_p = 1 / (s * sp.log(rr) / 2)  # |d zeta/ds| for zeta linear in log s between rr and sqrt(rr)
    cost = sp.integrate(zeta_p ** 2 * s, (s, rr, sp.sqrt(rr)))
    require(sp.simplify(cost + 2 / sp.log(rr)) == 0, f"cutoff cost {cost}")
    return "cost of the cutoff: 2/|log r| (times 2 pi and the length of the axes)"
