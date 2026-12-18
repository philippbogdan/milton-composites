"""Section 4 (A frame that releases one strain)."""
import itertools
import math
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

from common import check, close, require

R = sp.Rational


# ---------------------------------------------------------------------------- bending a rod

@check("s4_bend_strain", "(4.1)-(4.2): the psi' terms of grad u are skew and e(u) = -psi''(r) (du.xi)/(g^2|b|^4) b(x)b, d = 2, 3 (symbolic, du orthogonal to b)")
def _():
    for d in (2, 3):
        X = sp.Matrix(sp.symbols(f"X1:{d+1}", real=True))
        X0 = sp.Matrix(sp.symbols(f"o1:{d+1}", real=True))
        b = sp.Matrix(sp.symbols(f"b1:{d+1}", real=True))
        U0 = sp.Matrix(sp.symbols(f"u1:{d+1}", real=True))
        g = sp.symbols("g", positive=True)
        if d == 2:
            cc = sp.symbols("c", real=True)
            du = cc * sp.Matrix([-b[1], b[0]])
        else:
            cv = sp.Matrix(sp.symbols("c1:4", real=True))
            du = b.cross(cv)
        a = sp.symbols("a0:4", real=True)
        s = sp.symbols("s", real=True)
        psi = a[0] + a[1] * s + a[2] * s ** 2 + a[3] * s ** 3
        bb = (b.T * b)[0]
        r = (b.T * (X - X0))[0] / (g * bb)
        dot = (du.T * (X - X0))[0]
        u = U0 + psi.subs(s, r) * du - sp.diff(psi, s).subs(s, r) * dot / (g * bb) * b
        G = u.jacobian(X)
        e = (G + G.T) / 2
        want = -sp.diff(psi, s, 2).subs(s, r) * dot / (g ** 2 * bb ** 2) * (b * b.T)
        require(sp.simplify(e - want) == sp.zeros(d, d), f"strain formula d={d}")
        lin = {a[2]: 0, a[3]: 0}
        require(sp.simplify(e.subs(lin)) == sp.zeros(d, d), "the psi' terms are skew")
    return "d = 2, 3"


def _smooth_step():
    x = sp.symbols("x")
    e = lambda y: sp.exp(-1 / y)
    S = e(x) / (e(x) + e(1 - x))
    rr = sp.symbols("r")
    psi = S.subs(x, 2 * (rr - R(1, 4)))
    f0, f1, f2 = (sp.lambdify(rr, sp.diff(psi, rr, k), "numpy") for k in range(3))

    def ev(fun, r, outside):
        r = np.asarray(r, float)
        out = np.where(r <= 0.25, outside[0], outside[1]).astype(float)
        mid = (r > 0.25) & (r < 0.75)
        out[mid] = fun(r[mid])
        return out
    return (lambda r: ev(f0, r, (0, 1)), lambda r: ev(f1, r, (0, 0)), lambda r: ev(f2, r, (0, 0)))


@check("s4_bend_ends", "(4.1): with a smooth psi the rod displacement equals U_0 near z = 0 and U_0 + du near z = g, and |e(u)| <= sup|psi''| |du| rho/g^2")
def _():
    psi, dpsi, d2psi = _smooth_step()
    rr = np.linspace(0.2501, 0.7499, 20001)
    c2 = np.max(np.abs(d2psi(rr)))
    rng = np.random.default_rng(401)
    worst = 0
    for d in (2, 3):
        for _ in range(20):
            n = rng.normal(size=d); n /= np.linalg.norm(n)
            tang = rng.normal(size=d); tang -= tang @ n * n
            b = n + rng.uniform(0, 2) * tang / np.linalg.norm(tang)
            g = rng.uniform(0.5, 2)
            rho = rng.uniform(0.01, 0.24) * g
            X0, U0 = rng.normal(size=d), rng.normal(size=d)
            du = rng.normal(size=d); du -= du @ b / (b @ b) * b

            def u(X):
                r = b @ (X - X0) / (g * (b @ b))
                return U0 + psi(r) * du - dpsi(r) * (du @ (X - X0)) / (g * (b @ b)) * b

            def xi_sample():
                v = rng.normal(size=d); v -= v @ n * n
                return v / np.linalg.norm(v) * rho * rng.uniform(0, 1)
            for _ in range(10):
                xi = xi_sample()
                close(u(X0 + xi), U0, 1e-14, "end z = 0")
                close(u(X0 + xi + g * b), U0 + du, 1e-14, "end z = g")
                X = X0 + xi + rng.uniform(0, g) * b
                h = 1e-5
                Gm = np.array([(u(X + h * np.eye(d)[k]) - u(X - h * np.eye(d)[k])) / (2 * h) for k in range(d)]).T
                e = (Gm + Gm.T) / 2
                r = b @ (X - X0) / (g * (b @ b))
                want = -d2psi(r) * (du @ xi) / (g ** 2 * (b @ b) ** 2) * np.outer(b, b)
                close(e, want, 1e-6 * (1 + np.abs(want).max()), "strain")
                ratio = np.linalg.norm(e) / (c2 * np.linalg.norm(du) * rho / g ** 2)
                worst = max(worst, ratio)
    require(worst <= 1 + 1e-6, f"bound ratio {worst}")
    return f"max |e|/(sup|psi''| |du| rho/g^2) = {worst:.3f}"


@check("s4_bundle_stress", "a bundle stress (q/A) b(x)b is divergence free, has no traction on sides parallel to b, and passes the force q b through each section z = const when b.n = 1")
def _():
    rng = np.random.default_rng(402)
    for d in (2, 3):
        for _ in range(20):
            n = rng.normal(size=d); n /= np.linalg.norm(n)
            tang = rng.normal(size=d); tang -= tang @ n * n
            b = n + tang
            close(b @ n, 1, 1e-12, "b.n")
            q, A = rng.normal(), rng.uniform(0.1, 2)
            sig = q / A * np.outer(b, b)
            nu = rng.normal(size=d); nu -= nu @ b / (b @ b) * b  # a side normal
            close(sig @ nu, 0, 1e-12, "side traction")
            close(A * sig @ n, q * b, 1e-12, "force through a section")
    return "ok"


# ---------------------------------------------------------------------------- the planar frame

def planar_geometry(N, gamma0=Fr(1, 1000)):
    h = 1 / (N + gamma0)
    L = N * h
    g = gamma0 * h / 3
    p = h / 24
    ys = [(2 * r - 1) * h / 4 for r in range(1, 2 * N + 1)]
    eps = [(-1) ** (r + 1) for r in range(1, 2 * N + 1)]
    return h, L, g, p, ys, eps


@check("s4_planar_geometry", "planar frame with gamma_0 = 1/1000, p = h/24: 1-L = 3g <= 1/N, patches and collars (h/2 apart, half-width 2p = h/12) inside the face and disjoint, drift <= 4g << p, connectors (length h/3, longer than g) and arms placed as stated, arms overlap in (L+11g/8, L+13g/8)^2, last collar sign -1 (exact)")
def _():
    for N in (1, 2, 3, 7, 50, 1000):
        h, L, g, p, ys, eps = planar_geometry(N)
        require(1 - L == 3 * g and 1 - L <= Fr(1, N), "gap")
        require(2 * p == h / 12, "half-width")
        require(all(ys[r + 1] - ys[r] == h / 2 for r in range(2 * N - 1)), "spacing")
        require(ys[0] - 2 * p > 0 and ys[-1] + 2 * p < L, "collars inside the face")
        require(all(ys[r + 1] - 2 * p > ys[r] + 2 * p for r in range(2 * N - 1)), "collars disjoint")
        drift = g + g + 2 * g  # first rods (slope 1), collar continuation, last rods (slope <= 1 + eta|s| <= 2)
        require(drift == 4 * g and 4 * g < p, "drift")
        require(p / (4 * g) == Fr(125, 4), "p/(4g)")
        require(p / 2 + 2 * g < 2 * p, "continuation leaves through the collar top")
        require(all(0 < y - p / 2 - 4 * g and y + p / 2 + 4 * g < L for y in ys), "last rods land on the next block face")
        # connectors: heights inside the collar layer, lengths positive
        require(g < 3 * g / 2 - g / 8 and 3 * g / 2 + g / 8 < 2 * g, "connector heights")
        require(all(ys[r + 1] - 2 * p - (ys[r] + 2 * p) == h / 3 for r in range(2 * N - 1)), "connector length h/3")
        # connectors: length h/3 > g; the heights |z - 3g/2| <= g/8 in k parts with the middle half kept give the half-width g/(16k) <= p/k
        require(h / 3 > g and all(g / (16 * kk) < (h / 3) / 4 and g / (16 * kk) <= p / kk for kk in (2, 4, 10)), "connectors longer than g, half-width at most p/k")
        # arms, in global coordinates (x1, x2): face 1 has z = x1 - L, y = x2; face 2 has z = x2 - L, y = x1
        arm1 = ((L + 11 * g / 8, L + 13 * g / 8), (ys[-1], L + 13 * g / 8))
        arm2 = ((ys[-1], L + 13 * g / 8), (L + 11 * g / 8, L + 13 * g / 8))
        inter = tuple((max(a[0], b[0]), min(a[1], b[1])) for a, b in zip(arm1, arm2))
        require(inter == ((L + 11 * g / 8, L + 13 * g / 8),) * 2, f"arm overlap {inter}")
        require(ys[-1] > ys[-2] + 2 * p, "arm starts beyond the last connector")
        require(eps[0] == 1 and eps[-1] == -1, "signs")
        for kk in (2, 4, 10):  # a patch of length p in k even parts, middle half of each kept: halves with centroids p/2 apart
            segs = [(y0 + (i + Fr(1, 4)) * p / kk, y0 + (i + Fr(3, 4)) * p / kk) for y0 in [-p / 2] for i in range(kk)]
            lo = [s for s in segs if s[1] <= 0]; hi = [s for s in segs if s[0] >= 0]
            c_lo = sum((b * b - a * a) / 2 for a, b in lo) / sum(b - a for a, b in lo)
            c_hi = sum((b * b - a * a) / 2 for a, b in hi) / sum(b - a for a, b in hi)
            require(sum(b - a for a, b in segs) == p / 2 and c_hi - c_lo == p / 2, "planar halves")
        # what reaches above z = 2g: collars end at 2g, connectors and arms at 13g/8; so a section L+2g < x_i < 1 meets only last rods
        require(3 * g / 2 + g / 8 < 2 * g and 13 * g / 8 < 2 * g, "only last rods above 2g")
        for d in (2, 3):
            # the constant stress L^{1-d} H passes He_i / N^{d-1} through a tile of side h, as the bundles do
            require(L ** (1 - d) * h ** (d - 1) == Fr(1, N ** (d - 1)), "tile force")
            # tau_H - H = (L^{1-d} - 1)H + ... in the block, and the block misses a volume 1 - L^d: both O(h)
            require(0 < L ** (1 - d) - 1 <= (d - 1) * h and 1 - L ** d <= 3 * d * g, "O(h) terms")
    k_min = 4 * Fr(1, 24) / (Fr(1, 1000) / 3)  # half-width p/k below g/4 needs k > 4p/g
    return f"N = 1, 2, 3, 7, 50, 1000; p/(4g) = 125/4; the bending formula needs k > 4p/g = {k_min}"


@check("s4_planar_orthogonality", "planar frame: du.m_eps = 0 (first rods), du.l_eps = 0 (last rods), du.t = 0 (connectors); the corner body has one translation (e_1+e_2)/eta")
def _():
    eta, si = sp.symbols("eta s_i", real=True)
    n, t = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    for e in (1, -1):
        m = n + e * t
        l = m + eta * si * t
        du1 = (t - e * n) / eta
        du2 = si * n - (t - e * n) / eta
        require(sp.simplify((du1.T * m)[0]) == 0, "first rods")
        require(sp.simplify((du2.T * l)[0]) == 0, "last rods")
    for e1, e2 in ((1, -1), (-1, 1)):
        require(sp.simplify((((t - e2 * n) / eta - (t - e1 * n) / eta - (e1 - e2) * n / eta).T * sp.ones(2, 1))[0]) == 0
                and (((e1 - e2) * n / eta).T * t)[0] == 0, "connectors")
    E1, E2 = sp.Matrix([1, 0]), sp.Matrix([0, 1])
    c1 = (E2 - (-1) * E1) / eta  # face 1: n = e1, t = e2, eps = -1
    c2 = (E1 - (-1) * E2) / eta  # face 2: n = e2, t = e1, eps = -1
    require(sp.simplify(c1 - c2) == sp.zeros(2, 1) and sp.simplify(c1 - (E1 + E2) / eta) == sp.zeros(2, 1), "corner")
    return "ok"


def _cross2(x, F):
    return x[0] * F[1] - x[1] * F[0]


def planar_wrenches(N, eta, s, H, gamma0=1e-3):
    """All bundle forces of the planar frame with their points of action; returns the wrench on each body."""
    h, L, g, p, ys, eps = [float(v) if not isinstance(v, list) else v for v in planar_geometry(N, Fr(gamma0).limit_denominator(10 ** 9))]
    ys = [float(y) for y in ys]
    E = np.eye(2)
    bodies = {}

    def add(body, F, x):
        w = bodies.setdefault(body, np.zeros(3))
        w[:2] += F
        w[2] += _cross2(x, F)

    loads = {}
    flux = {}
    first = []
    for i in (0, 1):
        n, t = E[i], E[1 - i]
        al, be = H[i] @ n, H[i] @ t
        q = {e: 0.5 * (al + e * (be - eta * s[i] * al)) for e in (1, -1)}
        pos = lambda y, z: (L + z) * n + y * t
        dsum = 0.0
        flux[i] = np.zeros(2)
        for r in range(2 * N):
            e = eps[r]
            body = ("corner",) if r == 2 * N - 1 else ("collar", i, r)
            m = n + e * t
            l = m + eta * s[i] * t
            qq = q[e] / N
            if i == 0 and r == 2 * N - 1:
                qf = qq - eta * s[0] * al  # the lowered first bundle of the last collar of face one
            else:
                qf = qq
            first.append((body, i, r, qf, m, pos(ys[r], 0), pos(ys[r] + e * g, g), t))
            # last bundle: lower end on the collar, upper end on the next block (shifted back by e_i)
            x0, x1 = pos(ys[r] + 2 * e * g, 2 * g), pos(ys[r] + 2 * e * g + (e + eta * s[i]) * g, 3 * g)
            add(body, qq * l, x0)
            add(("block",), -qq * l, x1 - n)
            flux[i] += qq * l
            # connector r -> r+1
            dsum += eta * s[i] * q[e] / N
            if r < 2 * N - 1:
                body2 = ("corner",) if r + 1 == 2 * N - 1 else ("collar", i, r + 1)
                lc = -dsum
                add(body, lc * t, pos(ys[r] + 2 * p, 1.5 * g))
                add(body2, -lc * t, pos(ys[r + 1] - 2 * p, 1.5 * g))
    for body, i, r, qf, m, xb, xc, t in first:
        add(("block",), qf * m, xb)
        add(body, -qf * m, xc)
    # couples: on one first bundle of each body, +a and -a on the two halves, centroids (p/2) t apart
    couples = []
    for body in list(bodies):
        if body == ("block",):
            continue
        cand = [fb for fb in first if fb[0] == body]
        _, i, r, qf, m, xb, xc, t = cand[0]
        mom = bodies[body][2]
        # halves at +-(p/4) t carry +-a: on the collar (upper end) the moment changes by -a (p/2) t x m
        a = mom / ((p / 2) * _cross2(t, m))
        bodies[body][2] -= a * (p / 2) * _cross2(t, m)
        bodies[("block",)][2] += a * (p / 2) * _cross2(t, m)
        couples.append(abs(a))
    return bodies, flux, couples


@check("s4_planar_loads", "planar frame (symbolic): q_+ l_+ + q_- l_- = He_i; collar r receives delta_r t; the connector loads leave collars 1..2N-1 balanced and the last collar eta s_i alpha_i t; the corner body eta s1 alpha1 (e2 - e1) when H:F = 0, cancelled by lowering the m_- bundle; first bundles of a tile pass (He_i - eta s_i alpha_i t)/N")
def _():
    eta, s1, s2, h11, h12, h22 = sp.symbols("eta s1 s2 h11 h12 h22", real=True)
    H = sp.Matrix([[h11, h12], [h12, h22]])
    E = [sp.Matrix([1, 0]), sp.Matrix([0, 1])]
    s = [s1, s2]
    for N in (1, 2, 3):
        last = []
        for i in (0, 1):
            n, t = E[i], E[1 - i]
            al, be = (n.T * H * n)[0], (t.T * H * n)[0]
            q = {e: (al + e * (be - eta * s[i] * al)) / 2 for e in (1, -1)}
            l = {e: n + (e + eta * s[i]) * t for e in (1, -1)}
            m = {e: n + e * t for e in (1, -1)}
            require(sp.simplify(q[1] * l[1] + q[-1] * l[-1] - H * n) == sp.zeros(2, 1), "q l = He_i")
            require(sp.simplify(q[1] * m[1] + q[-1] * m[-1] - (H * n - eta * s[i] * al * t)) == sp.zeros(2, 1), "first bundles of a tile")
            eps = [(-1) ** (r + 1) for r in range(1, 2 * N + 1)]
            delta = [eta * s[i] * q[e] / N for e in eps]
            force = []
            for r in range(2 * N):
                e = eps[r]
                f = -q[e] / N * m[e] + q[e] / N * l[e]  # first bundle (upper end) and last bundle (lower end)
                require(sp.simplify(f - delta[r] * t) == sp.zeros(2, 1), "delta_r t")
                if r > 0:
                    f += sum(delta[: r]) * t  # connector from r-1 (upper end gets -load*t)
                if r < 2 * N - 1:
                    f += -sum(delta[: r + 1]) * t  # connector to r+1 (lower end gets load*t)
                force.append(sp.simplify(f))
            require(all(fr == sp.zeros(2, 1) for fr in force[:-1]), "collars balanced")
            require(sp.simplify(force[-1] - eta * s[i] * al * t) == sp.zeros(2, 1), "last collar")
            last.append(force[-1])
        corner = sp.simplify((last[0] + last[1]).subs(s2, -s1 * h11 / h22))
        want = eta * s1 * h11 * (E[1] - E[0])
        require(sp.simplify(corner - want) == sp.zeros(2, 1), "corner force")
        fix = eta * s1 * h11 * (E[0] - E[1])  # lowering the m_- = e1 - e2 bundle by eta s1 alpha1
        require(sp.simplify(corner + fix) == sp.zeros(2, 1), "balanced")
    return "N = 1, 2, 3"


@check("s4_planar_balance", "planar frame, all bundle forces placed at their sections: after one couple per body every collar and the corner body are balanced, the block receives zero force and moment, and each face passes He_i; couples scale with eta")
def _():
    rng = np.random.default_rng(403)
    worst = 0
    for N in (1, 2, 4):
        for _ in range(5):
            s = rng.uniform(-1, 1, 2)
            Hm = rng.normal(size=(2, 2)); Hm = Hm + Hm.T
            # project H onto H:F = 0 with F = diag(s)
            Fv = np.diag(s)
            Hm = Hm - np.sum(Hm * Fv) / np.sum(Fv * Fv) * Fv
            res = []
            for eta in (1e-2, 2e-2):
                bodies, flux, couples = planar_wrenches(N, eta, s, Hm)
                for body, w in bodies.items():
                    worst = max(worst, close(w, 0, 1e-11, f"wrench on {body}"))
                for i in (0, 1):
                    close(flux[i], Hm @ np.eye(2)[i], 1e-12, "flux He_i")
                res.append(max(couples))
            close(res[1] / res[0], 2, 1e-3, "couples proportional to eta")
    return f"max residual wrench {worst:.1e}"


@check("s4_block_moment", "sum_i e_i ^ He_i = 0 for symmetric H (d = 2, 3), and not for a general H")
def _():
    for d in (2, 3):
        Hs = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"h{min(i,j)}{max(i,j)}"))
        Hg = sp.Matrix(d, d, lambda i, j: sp.Symbol(f"g{i}{j}"))
        E = sp.eye(d)
        wedge = lambda A: sum((E[:, i] * (A * E[:, i]).T - (A * E[:, i]) * E[:, i].T for i in range(d)), sp.zeros(d, d))
        require(sp.simplify(wedge(Hs)) == sp.zeros(d, d), "symmetric")
        require(sp.simplify(wedge(Hg)) != sp.zeros(d, d), "general")
    return "ok"


@check("s4_tile_identity", "int_S |v - mean|^2 = (1/2|S|) iint |v(x)-v(y)|^2 <= c h iint |v(x)-v(y)|^2/|x-y|^d on a tile of side h, with c = (d-1)^{d/2}/2")
def _():
    rng = np.random.default_rng(404)
    for d in (2, 3):
        for _ in range(5):
            h = rng.uniform(0.01, 1)
            k = 12
            grid = (np.array(list(itertools.product(range(k), repeat=d - 1))) + 0.5) * h / k
            v = rng.normal(size=(len(grid), d))
            wgt = (h / k) ** (d - 1)
            area = h ** (d - 1)
            lhs = np.sum(np.sum((v - v.mean(0)) ** 2, 1)) * wgt
            D2 = np.sum((v[:, None] - v[None]) ** 2, 2)
            mid = np.sum(D2) * wgt ** 2 / (2 * area)
            close(lhs, mid, 1e-10, "variance identity")
            dist = np.linalg.norm(grid[:, None] - grid[None], axis=2)
            off = dist > 0
            rhs = (d - 1) ** (d / 2) / 2 * h * np.sum(D2[off] / dist[off] ** d) * wgt ** 2
            require(mid <= rhs + 1e-12, "inequality")
    return "ok"


# ---------------------------------------------------------------------------- the spatial frame

def space_vectors():
    w = [sp.Matrix([1, 1, 1]), sp.Matrix([1, 2, 3])]
    out = {}
    for i in range(3):
        n = sp.eye(3)[:, i]
        for a in range(2):
            pi = w[a] - (n.T * w[a])[0] * n
            v = pi / (pi.T * pi)[0]
            tt = n.cross(pi)
            tt = tt / sp.sqrt((tt.T * tt)[0])
            out[(i, a)] = (n, pi, v, tt)
    return w, out


@check("s4_space_directions", "spatial frame, w1 = (1,1,1), w2 = (1,2,3): m.n = l.n = 1, m.w_a = 0, l.w_a = eta s_i, w_a.v_ia = 1; m_ia0, m_ia1 span w_a^perp; pi_i1, pi_i2 independent, so t_i1, t_i2 span n^perp (exact)")
def _():
    eta, si = sp.symbols("eta s_i", real=True)
    w, V = space_vectors()
    for i in range(3):
        for a in range(2):
            n, pi, v, tt = V[(i, a)]
            require((w[a].T * v)[0] == 1, "w.v")
            ms = []
            for r in (0, 1):
                m = n - (n.T * w[a])[0] * v + r * tt
                l = m + eta * si * v
                require(sp.simplify((m.T * n)[0]) == 1 and sp.simplify((l.T * n)[0]) == 1, "m.n, l.n")
                require(sp.simplify((m.T * w[a])[0]) == 0, "m.w")
                require(sp.simplify((l.T * w[a])[0] - eta * si) == 0, "l.w")
                require(sp.simplify(((w[a] / eta).T * m)[0]) == 0, "first rods: du = w_a/eta orthogonal to m")
                require(sp.simplify(((si * n - w[a] / eta).T * l)[0]) == 0, "last rods: du = s_i n - w_a/eta orthogonal to l")
                ms.append(m)
            require(sp.Matrix.hstack(*ms, w[a]).rank() == 3, "span of w_a^perp")
        require(sp.Matrix.hstack(V[(i, 0)][1], V[(i, 1)][1]).rank() == 2, "pi independent")
        require(sp.Matrix.hstack(V[(i, 0)][3], V[(i, 1)][3]).rank() == 2, "t span n^perp")
    return "ok"


@check("s4_space_geometry", "spatial frame with gamma_0 = 1e-6, p = h/400: every rod drifts sideways by less than p/100; patches with guards of side 8p at (jh/5, h/2), 80p apart and at least h/5 - p from the edges of the tile, are disjoint inside the tile; collars stay in their guards; the shells (7g/6, 8g/6) and (10g/6, 11g/6) lie in the middle third, apart, below 2g; A = p^2/4 (exact)")
def _():
    w, V = space_vectors()
    slope = 0
    for i in range(3):
        for a in range(2):
            n, pi, v, tt = V[(i, a)]
            for r in (0, 1):
                mt = -(n.T * w[a])[0] * v + r * tt
                slope = max(slope, sp.sqrt((mt.T * mt)[0]))
                for sgn in (1, -1):  # eta |s_i| <= 1
                    lt = mt + sgn * v
                    slope = max(slope, sp.sqrt((lt.T * lt)[0]))
    gamma0 = R(1, 10 ** 6)
    for N in (1, 2, 10, 1000):
        h = 1 / (N + gamma0)
        g, p = gamma0 * h / 3, h / 400
        require(slope * g < p / 100, "rod drift")
        require(p / 2 + 3 * g * slope < 4 * p, "collars inside their guards")
        cs = [(j * h / 5, h / 2) for j in range(1, 5)]
        require(all(c[0] - 4 * p > 0 and c[0] + 4 * p < h and c[1] - 4 * p > 0 and c[1] + 4 * p < h for c in cs), "guards in the tile")
        require(all(cs[j + 1][0] - cs[j][0] == 80 * p for j in range(3)), "the patches are 80p apart")
        require(all(cs[j + 1][0] - cs[j][0] > 8 * p for j in range(3)), "guards disjoint")
        require(min(min(c[0], h - c[0], c[1], h - c[1]) for c in cs) - p / 2 >= h / 5 - p, "patches at least h/5 - p from the edges of their tiles")
    u1, u2 = R(7, 6), R(10, 6)
    sl = [(u1, u1 + R(1, 6)), (u2, u2 + R(1, 6))]
    require(all(1 <= a and b <= 2 for a, b in sl) and sl[0][1] < sl[1][0] and sl[1][1] < 2, "shells")
    k = sp.symbols("k", positive=True, integer=True)
    pp = sp.symbols("p", positive=True)
    require(sp.simplify(k ** 2 * (pp / (2 * k)) ** 2 - pp ** 2 / 4) == 0, "A = p^2/4")
    for kk in (2, 4, 10):  # k even: a patch [0,1]^2 split along one tangential coordinate
        sq = [((Fr(i) + Fr(1, 4)) / kk, (Fr(i) + Fr(3, 4)) / kk) for i in range(kk)]
        halves = [[s for s in sq if s[1] <= Fr(1, 2)], [s for s in sq if s[0] >= Fr(1, 2)]]
        meas = [sum(b - a for a, b in hh) * sum(b - a for a, b in sq) for hh in halves]
        cen = [sum((b * b - a * a) / 2 for a, b in hh) / sum(b - a for a, b in hh) for hh in halves]
        require(meas[0] == meas[1] == Fr(1, 8) and cen == [Fr(1, 4), Fr(3, 4)], "halves of a patch: equal sections, centroids p/2 apart")
    return f"largest slope {float(slope):.4f}, so drift/(p/100) <= {float(slope)/75:.4f}"


@check("s4_space_loads", "spatial frame: the loads q_iar exist, are linear in H and solve q_a0+q_a1 = n.Hn/2, sum q l = Hn; f_a = (eta/2) sum s_i H_ii v_ia and w_a.f_a = (eta/2) F:H; for H:F = 0, f_a lies in the span of m_1a0, m_1a1; first bundles pass Hn up to O(eta)")
def _():
    eta = sp.symbols("eta", real=True)
    s = sp.symbols("s1:4", real=True)
    hs = sp.symbols("h11 h12 h13 h22 h23 h33", real=True)
    H = sp.Matrix([[hs[0], hs[1], hs[2]], [hs[1], hs[3], hs[4]], [hs[2], hs[4], hs[5]]])
    w, V = space_vectors()
    fa = [sp.zeros(3, 1), sp.zeros(3, 1)]
    for i in range(3):
        n = sp.eye(3)[:, i]
        qs = sp.symbols(f"q{i}_00 q{i}_01 q{i}_10 q{i}_11")
        qd = {(0, 0): qs[0], (0, 1): qs[1], (1, 0): qs[2], (1, 1): qs[3]}
        ml = {}
        for a in range(2):
            _, pi, v, tt = V[(i, a)]
            for r in (0, 1):
                m = n - (n.T * w[a])[0] * v + r * tt
                ml[(a, r)] = (m, m + eta * s[i] * v)
        eqs = [qd[(a, 0)] + qd[(a, 1)] - H[i, i] / 2 for a in range(2)]
        tot = sum((qd[k] * ml[k][1] for k in qd), sp.zeros(3, 1)) - H * n
        eqs += list(tot)
        sol = sp.solve(eqs, qs, dict=True)
        require(len(sol) == 1 and all(k in sol[0] for k in qs), f"solvable on face {i}")
        sol = sol[0]
        for k in qs:
            require(sp.simplify(sol[k] - sum(sp.diff(sol[k], h) * h for h in hs)) == 0, "linear in H")
        passm = sum((sol[qd[k]] * ml[k][0] for k in qd), sp.zeros(3, 1))
        want = H * n - eta * s[i] * sum((H[i, i] / 2 * V[(i, a)][2] for a in range(2)), sp.zeros(3, 1))
        require(sp.simplify(passm - want) == sp.zeros(3, 1), "first bundles")
        for a in range(2):
            fa[a] += eta * s[i] * (sol[qd[(a, 0)]] + sol[qd[(a, 1)]]) * V[(i, a)][2]
    FH = sum(s[i] * H[i, i] for i in range(3))
    for a in range(2):
        want = eta / 2 * sum((s[i] * H[i, i] * V[(i, a)][2] for i in range(3)), sp.zeros(3, 1))
        require(sp.simplify(fa[a] - want) == sp.zeros(3, 1), "f_a")
        require(sp.simplify((w[a].T * fa[a])[0] - eta / 2 * FH) == 0, "w_a.f_a")
        f0 = fa[a].subs(hs[0], sp.solve(FH, hs[0])[0])
        n = sp.eye(3)[:, 0]
        _, pi, v, tt = V[(0, a)]
        M = sp.Matrix.hstack(n - (n.T * w[a])[0] * v, n - (n.T * w[a])[0] * v + tt)
        c = sp.symbols("c0 c1")
        sol = sp.solve(list(M * sp.Matrix(c) - f0), c, dict=True)
        require(len(sol) == 1, "f_a in span(m_1a0, m_1a1)")
    return "ok"


@check("s4_space_couples", "spatial frame: the four couple moments e_j ^ m_1ar (j = 2, 3; r = 0, 1) span all bivectors, for a = 1, 2; the planes e_1^perp and w_a^perp are distinct")
def _():
    w, V = space_vectors()
    n = sp.eye(3)[:, 0]
    for a in range(2):
        _, pi, v, tt = V[(0, a)]
        ms = [n - (n.T * w[a])[0] * v + r * tt for r in (0, 1)]
        biv = [sp.eye(3)[:, j].cross(m) for j in (1, 2) for m in ms]
        require(sp.Matrix.hstack(*biv).rank() == 3, "span")
        require(w[a].cross(n) != sp.zeros(3, 1), "planes distinct")
    return "ok"


def _box_meet(a, b):
    """Do the open boxes a = (lo, hi) and b = (lo, hi) meet?"""
    return all(max(a[0][q], b[0][q]) < min(a[1][q], b[1][q]) for q in range(3))


def _closed_open_meet(c, o):
    """Does the closed box c meet the open box o?"""
    return all(c[0][q] < o[1][q] and o[0][q] < c[1][q] for q in range(3))


@check("s4_space_what_meets_what", "Section 4.4, What meets what, with coordinates for every patch of every face and both labels (N = 1, 2, 3), g_1 = 7g/6, g_2 = 10g/6: the shells are disjoint; rods and collars lie within p of the centres of their patches, the centres over one face are at least 80p apart, and pieces over different faces are separated by x_j < L against x_j >= L; a collar meets the slab of its own label over its face in an open set, stays at the distance 3p from the slab of the other label and below L on the other faces; rods meet no shell; frames lie outside the block and inside (p, L+2g)^3, the block and rods inside the closed cube [0,1]^3, the last rods ending on x_i = 1; a slab minus the closed guards is connected, the guards of other faces miss it, the three slabs overlap outside all guards")
def _():
    w, V = space_vectors()
    vecs = {}
    for i in range(3):
        for a in range(2):
            n, pi, v, tt = V[(i, a)]
            for r in (0, 1):
                m = n - (n.T * w[a])[0] * v + r * tt
                vecs[(i, a, r)] = (np.array([float(x) for x in m]), np.array([float(x) for x in v]))
    gamma0 = Fr(1, 10 ** 6)
    worst_3p = math.inf
    for N in (1, 2, 3):
        h = 1 / (N + gamma0)
        L, g, p = N * h, gamma0 * h / 3, h / 400
        require(L + 3 * g == 1, "the gap ends at the next block")
        u = [Fr(7, 6) * g, Fr(10, 6) * g]  # g_1, g_2
        al = [L + uu for uu in u]
        slab = {(a, i): (tuple(al[a] if q == i else p for q in range(3)), tuple(al[a] + g / 6 for q in range(3)))
                for a in range(2) for i in range(3)}
        # patches: (face i, label a, r, centre); the four positions (jh/5, h/2) of a tile carry the labels in turn
        patches = []
        for i in range(3):
            tj = [q for q in range(3) if q != i]
            for ta in range(N):
                for tb in range(N):
                    for j, (a, r) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1)), start=1):
                        c = [None] * 3
                        c[i] = L
                        c[tj[0]] = ta * h + j * h / 5
                        c[tj[1]] = tb * h + h / 2
                        patches.append((i, a, r, c, tj))
        guard = {}
        own_guard = []
        for (i, a, r, c, tj) in patches:
            lo = [c[q] - 4 * p for q in range(3)]; hi = [c[q] + 4 * p for q in range(3)]
            lo[i], hi[i] = L, L + 3 * g
            guard.setdefault(a, []).append((i, (tuple(lo), tuple(hi))))
            own_guard.append((tuple(lo), tuple(hi)))
        # 1. the shells are disjoint, and the largest coordinate on shell a lies in (L + u_a, L + u_a + g/6)
        for i in range(3):
            for i2 in range(3):
                require(not _box_meet(slab[(0, i)], slab[(1, i2)]), "shells disjoint")
            for a in range(2):
                lo, hi = slab[(a, i)]
                require(lo[i] == al[a] and all(hi[q] == al[a] + g / 6 for q in range(3)), "largest coordinate")
        require((al[0], al[0] + g / 6) == (L + 7 * g / 6, L + 8 * g / 6) and (al[1], al[1] + g / 6) == (L + 10 * g / 6, L + 11 * g / 6), "printed ranges")
        fl = float
        pieces_by_face = {}
        for (i, a, r, c, tj), G in zip(patches, own_guard):
            m, v = vecs[(i, a, r)]
            cf = np.array([fl(x) for x in c])
            corners = [cf + s0 * fl(p) / 2 * np.eye(3)[tj[0]] + s1 * fl(p) / 2 * np.eye(3)[tj[1]] for s0 in (-1, 1) for s1 in (-1, 1)]
            collar = np.array([x + z * m for x in corners for z in (fl(g), 2 * fl(g))])
            first = np.array([x + z * m for x in corners for z in (0.0, fl(g))])
            last = np.array([x + 2 * fl(g) * m + fl(g) * (m + e * v) * s for x in corners for e in (-1.0, 1.0) for s in (0.0, 1.0)])
            # 2. the collar: within p of its centre, tangential coordinates in (p, L), heights (g, 2g)
            off = collar[:, tj] - cf[tj]
            for arr in (collar, first, last):
                require(np.max(np.linalg.norm(arr[:, tj] - cf[tj], axis=1)) < fl(p), "rods and collars lie within p of the centre of their patch")
            pieces_by_face.setdefault(i, []).append(cf)
            for arr in (collar, first, last):
                require(np.min(arr[:, i]) >= fl(L) - 1e-15, "a piece over face i has x_i >= L")
            for arr in (collar, first, last):
                require(np.min(arr[:, tj]) > fl(p) and np.max(arr[:, tj]) < fl(L), "tangential coordinates in (p, L)")
            require(g < u[a] and u[a] + g / 6 < 2 * g, "the collar crosses the height range of its own slab")
            # its cross-section there lies in the slab of its own label: tangential (p, L) inside (p, alpha_a + g/6)
            require(L < al[a] + g / 6, "own slab contains the cross-section")
            # the slab of the other label has lost the closed guard G of this patch: what is left of it lies beyond a side of G
            gap = min(min(np.min(collar[:, q]) - fl(G[0][q]), fl(G[1][q]) - np.max(collar[:, q])) for q in tj)
            worst_3p = min(worst_3p, gap / fl(p))
            require(gap >= 3 * fl(p), "distance 3p from the slab of the other label")
            # slabs over the other faces have x_j > L, the collar has x_j < L (checked above)
            for j in tj:
                for b in range(2):
                    require(slab[(b, j)][0][j] > L, "other faces")
            # 3. rods: heights [0, g] and [2g, 3g], slabs over this face at heights inside (g, 2g)
            require(abs(np.min(first[:, i]) - fl(L)) < 1e-12 and np.max(first[:, i]) <= fl(L + g) + 1e-15, "first rods")
            require(np.min(last[:, i]) >= fl(L + 2 * g) - 1e-15 and abs(np.max(last[:, i]) - 1.0) < 1e-12, "last rods")
            for b in range(2):
                require(L + g < slab[(b, i)][0][i] and slab[(b, i)][1][i] < L + 2 * g, "rods meet no slab over their face")
            # 4. the frame: outside the block, inside (p, L+2g)^3
            require(np.min(collar[:, i]) >= fl(L + g) - 1e-15 and np.max(collar[:, i]) <= fl(L + 2 * g) + 1e-15, "collar heights")
        for i, cs in pieces_by_face.items():
            cs = np.array(cs)
            dmin = min(np.linalg.norm(cs[q] - cs[q2]) for q in range(len(cs)) for q2 in range(q + 1, len(cs)))
            require(dmin >= 80 * fl(p) * (1 - 1e-12), f"centres over one face 80p apart: {dmin / fl(p)} p")
        for (a, i), (lo, hi) in slab.items():
            require(lo[i] > L, "a slab lies outside the block")
            require(all(lo[q] >= p and hi[q] < L + 2 * g for q in range(3)), "a slab lies inside (p, L+2g)^3")
        require(p > 0 and L + 2 * g < 1, "(p, L+2g)^3 inside (0,1)^3, at a positive distance from its boundary")
        # 5. a frame is a body
        for a in range(2):
            b = 1 - a
            for i in range(3):
                S = slab[(a, i)]
                tj = [q for q in range(3) if q != i]
                holes = []
                for (gi, G) in guard[b]:
                    if gi != i:
                        require(not _closed_open_meet(G, S), "guards of the other faces do not reach the slab")
                    else:
                        require(G[0][i] <= S[0][i] and S[1][i] <= G[1][i], "a guard crosses the slab")
                        require(all(S[0][q] < G[0][q] and G[1][q] < S[1][q] for q in tj), "a guard lies inside the cross-section")
                        holes.append(G)
                xs = sorted({S[0][tj[0]], S[1][tj[0]]} | {G[k][tj[0]] for G in holes for k in (0, 1)})
                ys = sorted({S[0][tj[1]], S[1][tj[1]]} | {G[k][tj[1]] for G in holes for k in (0, 1)})
                free = set()
                for kx in range(len(xs) - 1):
                    for ky in range(len(ys) - 1):
                        mx, my = (xs[kx] + xs[kx + 1]) / 2, (ys[ky] + ys[ky + 1]) / 2
                        if not any(G[0][tj[0]] <= mx <= G[1][tj[0]] and G[0][tj[1]] <= my <= G[1][tj[1]] for G in holes):
                            free.add((kx, ky))
                start = next(iter(free))
                seen, stack = {start}, [start]
                while stack:
                    kx, ky = stack.pop()
                    for nb in ((kx + 1, ky), (kx - 1, ky), (kx, ky + 1), (kx, ky - 1)):
                        if nb in free and nb not in seen:
                            seen.add(nb); stack.append(nb)
                require(len(seen) == len(free), "the slab minus the guards is connected")
                for i2 in range(i + 1, 3):
                    S2 = slab[(a, i2)]
                    X = (tuple(max(S[0][q], S2[0][q]) for q in range(3)), tuple(min(S[1][q], S2[1][q]) for q in range(3)))
                    require(all(X[0][q] < X[1][q] for q in range(3)), "slabs overlap")
                    require(not any(_closed_open_meet(G, X) for c_ in (0, 1) for (_, G) in guard[c_]), "the overlap of two slabs misses every guard")
    return f"108 patches at N = 3; least distance from a collar to the slab of the other label {worst_3p:.4f} p"


# ---------------------------------------------------------------------------- fibres

def K_sets(jmax):
    K = [[(Fr(1, 8), Fr(7, 8))]]
    for j in range(1, jmax + 1):
        gap = Fr(1, 2 ** (2 * j + 1))  # = (|K_{j-1}| - |K_j|)/2^{j-1}
        new = []
        for a, b in K[-1]:
            c = (a + b) / 2
            require(gap < b - a, "the removed interval fits")
            new += [(a, c - gap / 2), (c + gap / 2, b)]
        K.append(new)
    return K


@check("s4_fibres_K", "K_0 = [1/8,7/8]; K_j has 2^j equal intervals, |K_j| = 1/2 + 2^{-j-2}, intervals shorter than 2^{-j}, nested, symmetric about 1/2, length tending to 1/2; a scaled copy in each half of a segment keeps the measure and centroid of each half (exact)")
def _():
    Ks = K_sets(16)
    for j, K in enumerate(Ks):
        lens = {b - a for a, b in K}
        require(len(K) == 2 ** j and len(lens) == 1, f"equal intervals j={j}")
        tot = sum(b - a for a, b in K)
        require(tot == Fr(1, 2) + Fr(1, 2 ** (j + 2)), f"length j={j}")
        require(max(lens) < Fr(1, 2 ** j), "short intervals")
        require(sorted((1 - b, 1 - a) for a, b in K) == sorted(K), "symmetric")
        if j:
            require(all(Ks[j - 1][i // 2][0] <= a and b <= Ks[j - 1][i // 2][1] for i, (a, b) in enumerate(K)), "nested")
        # a segment [0, l] = two halves; in each, K_j scaled to length l/2
        l = Fr(1)
        for half in (0, 1):
            pieces = [(half * l / 2 + a * l / 2, half * l / 2 + b * l / 2) for a, b in K]
            meas = sum(b - a for a, b in pieces)
            cen = sum((b * b - a * a) / 2 for a, b in pieces) / meas
            require(cen == half * l / 2 + l / 4, "centroid of the half")
            require(meas == l / 2 * tot, "measure of the half")
    require(tot - Fr(1, 2) == Fr(1, 2 ** 18), "tends to 1/2")
    return f"j <= 16; |K_16| - 1/2 = 2^-18"
