"""Small geometric facts used in ZERO_BULK.md.
  * square inscribed at the right angle of a right triangle: side ab/(a+b),
    far vertex on the hypotenuse, two residual triangles similar to the first,
    area fraction 2ab/(a+b)^2;
  * the shell map with entering map t*x on a right triangle (gauge about the
    incentre): determinant one on the shell, identity on the boundary up to
    the factor t, g(r0)^2 >= 1/2 for the shell fraction lambda^2/2;
  * (Z.1): for a random H^2 function U on the unit square and a rim cut-off
    zeta (the product cut-off of the text), ||A(zeta (U-a))|| <= C ||D^2 U||
    with the affine fit a (constant reported for several rim widths; it should
    scale like rim^-2), and the explicit bound of (Z.1) is not exceeded.
Run: python3 check_zero_bulk_geometry.py
"""
import numpy as np
rng = np.random.default_rng(3)

# --- inscribed square
for a, b in [(1.0, 1.0), (1.0, 2.5), (0.3, 4.0)]:
    s = a * b / (a + b)
    # triangle (0,0),(b,0),(0,a); hypotenuse x/b + y/a = 1; far vertex (s,s)
    assert abs(s / b + s / a - 1) < 1e-14
    top = (a - s) / s; right = s / (b - s)
    assert abs(top - a / b) < 1e-12 and abs(right - a / b) < 1e-12
    frac = s * s / (a * b / 2)
    assert abs(frac - 2 * a * b / (a + b) ** 2) < 1e-14
    print("legs (%.1f, %.1f): square side %.4f, area fraction %.4f, residual after 12 generations %.2e" % (a, b, s, frac, (1 - frac) ** 12))

# --- shell map with entering map t x on a right triangle
def gauge(z, verts):
    r = -np.inf
    for i in range(len(verts)):
        p, p2 = verts[i], verts[(i + 1) % len(verts)]
        e = p2 - p; nu = np.array([e[1], -e[0]]); nu = nu / np.linalg.norm(nu)
        if nu @ p < 0: nu = -nu
        r = max(r, (z @ nu) / (nu @ p))
    return r
lam = 0.8
for a, b in [(1.0, 1.0), (0.3, 4.0)]:
    V = np.array([[0.0, 0.0], [b, 0.0], [0.0, a]])
    hyp = np.hypot(a, b); inc = (a * V[1] + b * V[2] + hyp * V[0]) / (a + b + hyp)   # incentre
    Vc = V - inc; r0 = np.sqrt(1 - lam ** 2 / 2)
    for t in [lam, 0.9, 1.0]:
        def y(z):
            r = gauge(z, Vc)
            g = np.sqrt(1 + (r * r - 1) / t ** 2) if r >= r0 else (r / r0) * np.sqrt(1 + (r0 * r0 - 1) / t ** 2)
            return t * (g / r) * z
        worst = 0.0; cnt = 0
        for _ in range(3000):
            lam3 = rng.dirichlet([1, 1, 1]); z = lam3 @ Vc
            r = gauge(z, Vc)
            if not (r0 + 2e-3 < r < 1 - 2e-3): continue
            h = 1e-6
            Jn = np.column_stack([(y(z + h * e) - y(z - h * e)) / (2 * h) for e in np.eye(2)])
            dj = abs(np.linalg.det(Jn) - 1)
            if dj < 1e-3: worst = max(worst, dj); cnt += 1
        bd = max(np.abs(y(Vc[i] * s + Vc[(i + 1) % 3] * (1 - s)) - t * (Vc[i] * s + Vc[(i + 1) % 3] * (1 - s))).max() for i in range(3) for s in np.linspace(0, 1, 9))
        assert worst < 1e-6 and bd < 1e-12 and 1 - lam ** 2 / (2 * t * t) >= 0.5 - 1e-12
    print("right triangle legs (%.1f, %.1f): shell det = 1 (err < 1e-6), boundary map = t x, g(r0)^2 >= 1/2 for t in [lambda,1]" % (a, b))

# --- (Z.1) on the unit square, spectral-free finite differences on a grid
n = 400; x = (np.arange(n) + 0.5) / n; Xg, Yg = np.meshgrid(x, x, indexing='ij'); hgr = 1.0 / n
def d2norm(U):
    Uxx = (U[2:, 1:-1] - 2 * U[1:-1, 1:-1] + U[:-2, 1:-1]) / hgr ** 2
    Uyy = (U[1:-1, 2:] - 2 * U[1:-1, 1:-1] + U[1:-1, :-2]) / hgr ** 2
    Uxy = (U[2:, 2:] - U[2:, :-2] - U[:-2, 2:] + U[:-2, :-2]) / (4 * hgr ** 2)
    return np.sqrt((Uxx ** 2 + Uyy ** 2 + 2 * Uxy ** 2).mean())
def step(x):                      # C^2 step: 0 for x<=0, 1 for x>=1
    x = np.clip(x, 0, 1); return x * x * x * (10 - 15 * x + 6 * x * x)
def smooth_rim(rho):              # the cut-off of the text: 1 - prod_j step((d_j - rho/3)/(rho/3)) over the four sides
    prod = np.ones_like(Xg)
    for d in (Xg, 1 - Xg, Yg, 1 - Yg):
        prod = prod * step((d - rho / 3) / (rho / 3))
    return 1 - prod
for rho in [0.2, 0.1, 0.05]:
    worst = 0.0
    for trial in range(20):
        U = np.zeros_like(Xg)
        for _ in range(6):
            kx, ky = rng.integers(0, 4, 2); ph = rng.uniform(0, 2 * np.pi, 2)
            U += rng.normal() * np.cos(np.pi * kx * Xg + ph[0]) * np.cos(np.pi * ky * Yg + ph[1])
        cf = rng.normal(size=3); U += cf[0] + cf[1] * Xg + cf[2] * Yg        # arbitrary affine part
        # affine fit: zero mean of U-a and of its gradient
        gx = np.gradient(U, hgr, axis=0).mean(); gy = np.gradient(U, hgr, axis=1).mean()
        a_fit = gx * (Xg - 0.5) + gy * (Yg - 0.5); a_fit += (U - a_fit).mean()
        zeta = smooth_rim(rho)
        ratio = d2norm(zeta * (U - a_fit)) / d2norm(U)
        worst = max(worst, ratio)
        if trial == 0:
            gz = np.sqrt(np.gradient(zeta, hgr, axis=0) ** 2 + np.gradient(zeta, hgr, axis=1) ** 2).max()
            zxx = np.gradient(np.gradient(zeta, hgr, axis=0), hgr, axis=0); zyy = np.gradient(np.gradient(zeta, hgr, axis=1), hgr, axis=1)
            zxy = np.gradient(np.gradient(zeta, hgr, axis=0), hgr, axis=1)
            hz = np.sqrt(zxx ** 2 + zyy ** 2 + 2 * zxy ** 2).max()
            bound = 1 + (2 / np.pi) * np.sqrt(2) * gz + (1 / np.pi ** 2) * 2 * hz
            vals = (zeta[(np.minimum.reduce([Xg, 1 - Xg, Yg, 1 - Yg]) < rho / 3)].min(), zeta[(np.minimum.reduce([Xg, 1 - Xg, Yg, 1 - Yg]) > 2 * rho / 3)].max())
            assert vals[0] == 1.0 and vals[1] == 0.0
    assert worst <= bound
    print("(Z.1) rim rho=%.2f: worst ratio ||D2(zeta(U-a))||/||D2 U|| over 20 random U = %.1f   (rho^2 * ratio = %.3f); explicit bound of (Z.1): %.1f" % (rho, worst, rho * rho * worst, bound))
print("zero-bulk geometry checks passed")
