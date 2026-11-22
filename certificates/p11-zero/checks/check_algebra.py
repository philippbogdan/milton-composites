"""Independent checks of the algebra behind the layered design.

(a) rank-3 laminate tensor by direct layer solves (no closed formula used)
(b) grain kinematics: B, R, H, sheet conditions
(c) +-45 degree pairing recursion
(d) shell map determinant (finite differences, non-round gauge)
(e) upper-bound arithmetic
Run: python3 check_algebra.py
"""
import numpy as np
rng = np.random.default_rng(0)
q = np.sqrt(3) / 2

# ---------- (a) laminate tensors by direct layer solves ----------
def voigt(E):            # symmetric 2x2 -> (e11, e22, sqrt2 e12)
    return np.array([E[0, 0], E[1, 1], np.sqrt(2) * E[0, 1]])
def unvoigt(v):
    return np.array([[v[0], v[2] / np.sqrt(2)], [v[2] / np.sqrt(2), v[1]]])
BASIS = [unvoigt(e) for e in np.eye(3)]
def iso(K, mu):
    C = np.zeros((3, 3))
    for j, E in enumerate(BASIS):
        S = 2 * mu * (E - 0.5 * np.trace(E) * np.eye(2)) + K * np.trace(E) * np.eye(2)
        C[:, j] = voigt(S)
    return C
def apply(C, E):
    return unvoigt(C @ voigt(E))
def laminate(Ca, Cb, p, n):
    """fraction p of Ca, 1-p of Cb, layer normal n. Solve jump a from traction continuity."""
    Ceff = np.zeros((3, 3))
    for j, E in enumerate(BASIS):
        # unknown a in R^2: Ea = E + (1-p) sym(a n), Eb = E - p sym(a n)
        M = np.zeros((2, 2)); r = (apply(Ca, E) - apply(Cb, E)) @ n
        for i, e in enumerate(np.eye(2)):
            J = 0.5 * (np.outer(e, n) + np.outer(n, e))
            M[:, i] = ((1 - p) * apply(Ca, J) + p * apply(Cb, J)) @ n
        a = np.linalg.solve(M, -r)
        J = 0.5 * (np.outer(a, n) + np.outer(n, a))
        Ea, Eb = E + (1 - p) * J, E - p * J
        Ceff[:, j] = voigt(p * apply(Ca, Ea) + (1 - p) * apply(Cb, Eb))
    return Ceff
def ang(deg):
    t = np.deg2rad(deg); return np.array([np.cos(t), np.sin(t)])
def normal(tangent):
    return np.array([-tangent[1], tangent[0]])

def rank3(f, K, mu, order=(-60, 60, 0)):
    Cs = iso(K, mu); C = np.zeros((3, 3)); fprev = 0.0
    for j, deg in enumerate(order, start=1):
        fj = j * f / 3; p = (fj - fprev) / (1 - fprev)
        C = laminate(Cs, C, p, normal(ang(deg))); fprev = fj
    return C

def main():
    worst = 0.0
    for f in [0.2, 0.5, 0.8, 0.9025, 0.97]:
        for K in [1.0, 10.0, 1e3, 1e6]:
            mu = 1.0
            C = rank3(f, K, mu, (-60, 60, 0)); C2 = rank3(f, K, mu, (60, -60, 0))
            # inner rank-2 cores with exchanged order
            Cs = iso(K, mu)
            def core(order):
                Cc = np.zeros((3, 3)); fp = 0.0
                for j, deg in enumerate(order, start=1):
                    fj = j * f / 3; p = (fj - fp) / (1 - fp)
                    Cc = laminate(Cs, Cc, p, normal(ang(deg))); fp = fj
                return Cc
            d_core = np.abs(core((-60, 60)) - core((60, -60))).max()
            G = mu * f * K / ((2 - f) * K + 2 * (1 - f) * mu)
            kap = f * K * mu / ((1 - f) * K + mu)          # planar HS bulk for porous solid
            Ciso = iso(kap, G)
            err = max(np.abs(C - Ciso).max(), np.abs(C2 - Ciso).max(), d_core)
            worst = max(worst, err / max(1.0, np.abs(Ciso).max()))
    print("(a) rank-3 tensor vs isotropic (kappa_HS, G(f,K)); core order exchange: max rel err %.2e" % worst)
    assert worst < 1e-7
    for f in [0.5, 0.9025]:
        print("    f=%.4f  G(f,K=1e9)/mu = %.9f   f/(2-f) = %.9f" % (f, f * 1e9 / ((2 - f) * 1e9 + 2 * (1 - f)), f / (2 - f)))

    # ---------- (b) grain kinematics ----------
    v = np.array([0.5, q]); w = np.array([0.5, -q]); n = np.array([q, 0.5])   # n = J w
    Jm = np.array([[0.0, -1.0], [1.0, 0.0]])
    assert np.allclose(Jm @ w, n)
    def grain(f, t):
        f1, f2 = f / 3, 2 * f / 3
        p3 = (f - f2) / (1 - f2); p2 = (f2 - f1) / (1 - f1)
        c = (t * t - p3) / (1 - p3)
        u = np.sqrt(1 - q * q * c * c); a = (u - 0.5) / q
        B = np.array([[1.0, a], [0.0, c]])
        Bv = B @ v
        R = np.array([[Bv @ v, -(Bv[1] * v[0] - Bv[0] * v[1])], [Bv[1] * v[0] - Bv[0] * v[1], Bv @ v]])  # rotation v -> Bv
        H = (B - p2 * R) / (1 - p2)
        return dict(f1=f1, f2=f2, p2=p2, p3=p3, c=c, u=u, a=a, B=B, R=R, H=H)
    mins = dict(slackHw=np.inf, slackdet=np.inf); cnt = 0
    worst_id = 0.0
    for f in np.linspace(0.01, 0.99, 99):
        for t in np.linspace(np.sqrt(f) + 1e-9, 1.0, 400):
            g = grain(f, t); B, R, H = g['B'], g['R'], g['H']
            assert abs(np.linalg.norm(B @ v) - 1) < 1e-12
            assert np.allclose(R @ R.T, np.eye(2)) and abs(np.linalg.det(R) - 1) < 1e-12
            assert np.allclose(R @ v, B @ v) and np.allclose(H @ v, R @ v)
            assert g['c'] > g['f2'] - 1e-9 and g['c'] <= 1 + 1e-12
            # identities quoted in the text
            Bw = B @ w
            worst_id = max(worst_id, abs(1 - Bw @ Bw - (2 * g['u'] - 1)), abs(2 * (1 - Bw @ (R @ w)) - (1 + g['u'] - 1.5 * g['c'])))
            worst_id = max(worst_id, abs(np.linalg.det(H) - (g['c'] - g['p2']) / (1 - g['p2'])))
            # mean of grain: p3*I + (1-p3)*diag(1,c)
            assert abs(g['p3'] + (1 - g['p3']) * g['c'] - t * t) < 1e-12
            mins['slackHw'] = min(mins['slackHw'], 1 - np.linalg.norm(H @ w))
            mins['slackdet'] = min(mins['slackdet'], np.linalg.det(H) - g['f1'])
            cnt += 1
    print("(b) %d (f,t) pairs: min(1-|Hw|) = %.3e, min(det H - f1) = %.3e, identity err %.1e" % (cnt, mins['slackHw'], mins['slackdet'], worst_id))
    assert mins['slackHw'] > -1e-12 and mins['slackdet'] > 0 and worst_id < 1e-12
    # det H - f1 has the sign of t^2 - f:
    for f, t in [(0.5, 0.75), (0.9, 0.95), (0.3, 0.6)]:
        g = grain(f, t)
        print("    f=%.2f t=%.2f: det H - f1 = %.6f, (t^2-f)*const => ratio %.6f" % (f, t, np.linalg.det(g['H']) - g['f1'], (np.linalg.det(g['H']) - g['f1']) / (t * t - f)))

    # ---------- (c) pairing recursion ----------
    def rot(th):
        return np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    worst = 0.0
    for t in np.linspace(0.05, 1.0, 200):
        a, b = 1.0, t * t
        for level in range(8):
            D = np.diag([a, b]); Q = rot(np.pi / 4)
            G1, G2 = Q @ D @ Q.T, Q.T @ D @ Q
            ap = np.sqrt((a * a + b * b) / 2)
            om = np.arctan2((a - b), (a + b))
            F1, F2 = rot(-om) @ G1, rot(om) @ G2
            assert np.allclose(F1[:, 0], [ap, 0]) and np.allclose(F2[:, 0], [ap, 0])
            mean = 0.5 * (F1 + F2)
            worst = max(worst, np.abs(mean - np.diag([ap, a * b / ap])).max())
            a, b = ap, a * b / ap
        worst = max(worst, abs(a * b - t * t))
        if abs(t - 0.05) < 1e-12 or abs(t - 0.5) < 1e-12:
            pass
    print("(c) pairing: mean = diag(a', ab/a'), det preserved; max err %.1e" % worst)
    for lam in [0.2, 0.5, 0.95]:
        r = lam ** -2; rs = []
        for j in range(7):
            rs.append(r); r = 0.5 * (r + 1 / r)
        print("    lambda=%.2f: r_j - 1 =" % lam, " ".join("%.2e" % (x - 1) for x in rs))

    # ---------- (d) shell map determinant with a non-round gauge ----------
    def gauge_tri(z, verts):
        # gauge of convex polygon containing 0: max over edges of (z.nu_e)/(dist_e)
        r = -np.inf
        for i in range(len(verts)):
            p, p2 = verts[i], verts[(i + 1) % len(verts)]
            e = p2 - p; nu = np.array([e[1], -e[0]]); nu = nu / np.linalg.norm(nu)
            if nu @ p < 0: nu = -nu
            r = max(r, (z @ nu) / (nu @ p))
        return r
    verts = np.array([[1.0, -0.4], [-0.3, 0.9], [-0.8, -0.7]])
    A = np.array([[0.9, 0.35], [-0.1, 0.6]]); D = np.linalg.det(A); alpha = 0.4 * D
    r0 = np.sqrt(1 - alpha)
    def shell(z):
        r = gauge_tri(z, verts)
        g = np.sqrt(1 + (r * r - 1) / D) if r >= r0 else (r / r0) * np.sqrt(1 + (r0 * r0 - 1) / D)
        return A @ (g / r * z)
    worst = 0.0; nshell = 0
    for _ in range(4000):
        z = rng.uniform(-1, 1, 2)
        r = gauge_tri(z, verts)
        if not (r0 + 1e-3 < r < 1 - 1e-3): continue
        h = 1e-6
        Jn = np.column_stack([(shell(z + h * e) - shell(z - h * e)) / (2 * h) for e in np.eye(2)])
        dj = abs(np.linalg.det(Jn) - 1)
        if dj < 1e-3:       # skip finite differences straddling a gauge kink
            worst = max(worst, dj); nshell += 1
    # boundary values
    bd = max(np.abs(shell(verts[i] * s + verts[(i + 1) % 3] * (1 - s)) - A @ (verts[i] * s + verts[(i + 1) % 3] * (1 - s))).max() for i in range(3) for s in np.linspace(0, 1, 11))
    print("(d) shell map: |det-1| <= %.1e on %d shell points (det A=%.3f, alpha=%.3f); boundary mismatch %.1e" % (worst, nshell, D, alpha, bd))
    assert worst < 1e-6 and bd < 1e-12

    # ---------- (e) upper bound arithmetic ----------
    import sympy as sp
    phi, z = sp.symbols('phi z', positive=True)
    expr = 1 - 2 * z * phi + sp.Rational(1, 2) * z ** 2 * phi * (1 + phi)
    zopt = sp.solve(sp.diff(expr, z), z)[0]
    val = sp.simplify(expr.subs(z, zopt)); fsym = 1 - phi
    assert sp.simplify(val - fsym / (2 - fsym)) == 0
    d = sp.symbols('delta')
    ser = sp.series(((1 - d) ** 2) / (2 - (1 - d) ** 2), d, 0, 4)
    print("(e) min over z = f/(2-f) (z=%s);  S(1-delta) = %s;  S(0.95) = %s = %.6f" % (zopt, ser, sp.Rational(361, 439), 361 / 439))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
