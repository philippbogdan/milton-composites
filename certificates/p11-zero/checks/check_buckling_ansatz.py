"""Numerical instance of the two-scale sheet-buckling map
    Y = H x + L chi_c k Gamma(s/L) + l chi_f b_s psi(z/l)
with cut-offs, for H(t) taken from the grain kinematics.  Sampled gradients by
central differences.  Reports the determinant and energy statistics that the
written proof asserts.   Run: python3 check_buckling_ansatz.py
"""
import numpy as np
rng = np.random.default_rng(1)
q = np.sqrt(3) / 2
v = np.array([0.5, q]); w = np.array([0.5, -q]); n = np.array([q, 0.5])
Jm = np.array([[0.0, -1.0], [1.0, 0.0]])

def grain_H(f, t):
    f1, f2 = f / 3, 2 * f / 3
    p3 = (f - f2) / (1 - f2); p2 = (f2 - f1) / (1 - f1)
    c = (t * t - p3) / (1 - p3)
    u = np.sqrt(1 - q * q * c * c); a = (u - 0.5) / q
    B = np.array([[1.0, a], [0.0, c]]); Bv = B @ v
    cs, sn = Bv @ v, Bv[1] * v[0] - Bv[0] * v[1]
    R = np.array([[cs, -sn], [sn, cs]])
    return (B - p2 * R) / (1 - p2), f1

# smooth kernel CDF and its primitive (kernel (15/16)(1-x^2)^2 on [-1,1])
def S(x):
    x = np.clip(x, -1, 1)
    return 0.5 + (15 / 16) * (x - 2 * x ** 3 / 3 + x ** 5 / 5)
def S2(x):
    xc = np.clip(x, -1, 1)
    base = (xc + 1) / 2 + (15 / 16) * (xc ** 2 / 2 - xc ** 4 / 6 + xc ** 6 / 30 - 11 / 30)
    return base + np.maximum(x - 1, 0.0)
def cut(x, lo, hi):      # C^1 cut-off: 0 for x<=lo, 1 for x>=hi
    return S(2 * (x - lo) / (hi - lo) - 1)
def box(x, lo, hi):
    return cut(x, lo, hi) * cut(1 - x, lo, hi)

def make_map(H, p, L, l, om):
    h, k = H @ w, H @ n
    d = h[0] * k[1] - h[1] * k[0]
    A2, B2, C2 = k @ k, 2 * h @ k, h @ h - 1.0
    disc = max(B2 * B2 - 4 * A2 * C2, 0.0)
    gp, gm = (-B2 + np.sqrt(disc)) / (2 * A2), (-B2 - np.sqrt(disc)) / (2 * A2)
    th = 0.5 if gp - gm < 1e-14 else -gm / (gp - gm)      # weight of gp, zero mean
    a0 = 0.5 - th / 2; b0 = 0.5 + th / 2                  # plateau of gp is [a0,b0]
    def gamma(xi):
        x = xi - np.floor(xi)
        m = S((x - a0) / om) - S((x - b0) / om)
        return gm + (gp - gm) * m
    def Gam(xi):
        x = xi - np.floor(xi)
        M = om * (S2((x - a0) / om) - S2((x - b0) / om)) - om * (S2(-a0 / om) - S2(-b0 / om))
        return gm * x + (gp - gm) * M
    def psi(zeta):
        x = zeta - np.floor(zeta)
        return np.where(x < p, x, p - (p / (1 - p)) * (x - p))
    def Y(X):                                 # X: (N,2) reference points
        s, z = X @ w, X @ n
        chic = box(s, 0.05, 0.15) * box(z, 0.05, 0.15)
        chif = box(s, 0.20, 0.30) * box(z, 0.20, 0.30)
        g = gamma(s / L)
        ps = h[None, :] + g[:, None] * k[None, :]
        Jp = ps @ Jm.T
        bs = Jp / (ps ** 2).sum(1)[:, None] - k[None, :]
        return X @ H.T + (L * chic * Gam(s / L))[:, None] * k[None, :] + (l * chif * psi(z / l))[:, None] * bs
    return Y, dict(h=h, k=k, d=d, gp=gp, gm=gm, th=th)

def grad(Y, X, eps=2e-9):
    G = np.zeros((len(X), 2, 2))
    for j in range(2):
        e = np.zeros(2); e[j] = eps
        G[:, :, j] = (Y(X + e) - Y(X - e)) / (2 * eps)
    return G

def run(f, t, L=1 / 40, l=1 / 4000000, om=0.05, N=400000):
    H, p = grain_H(f, t)
    Y, info = make_map(H, p, L, l, om)
    # sample in (s,z) coordinates on the unit square
    sz = rng.uniform(0.0, 1.0, (N, 2))
    X = sz[:, :1] * w[None, :] + sz[:, 1:] * n[None, :]
    zeta = sz[:, 1] / l; frac = zeta - np.floor(zeta)
    ok = (np.abs(frac - p) > 0.03) & (frac > 0.03) & (frac < 0.97)   # keep the FD stencil off the stripe boundaries (eps/l = 0.008)
    X, sz, frac = X[ok], sz[ok], frac[ok]
    G = grad(Y, X)
    det = G[:, 0, 0] * G[:, 1, 1] - G[:, 0, 1] * G[:, 1, 0]
    W = 0.5 * ((G ** 2).sum((1, 2)) - 2)
    inner = (np.abs(sz[:, 0] - 0.5) < 0.2) & (np.abs(sz[:, 1] - 0.5) < 0.2)
    solid = frac < p
    si, vi, col = inner & solid, inner & ~solid, ~inner
    d = info['d']
    out = dict(f=f, t=t, d=d, p=p,
               det_solid_dev=np.abs(det[si] - 1).max(),
               W_solid_mean=W[si].mean(), bend_frac=(W[si] > 1e-3).mean(), W_solid_max=W[si].max(),
               det_void_min=det[vi].min(), det_void_pred=(d - p) / (1 - p),
               det_collar_min=det[col].min(), gradmax=np.abs(G).max())
    return out

print("H from the grain kinematics; sheets fraction p=f/3; L=1/40, l=L/1e5, omega=0.05")
print(" f     t      d=detH   p      max|det-1|sol  <W>sol   bendfrac  Wmax   mindet void (pred)   mindet collar  max|grad|")
for f, lam in [(0.85, 0.95), (0.60, 0.80), (0.24, 0.50)]:
    for t in [1.0, 1 - 1e-4, 0.5 * (1 + lam), lam]:
        o = run(f, t)
        print("%.2f  %.4f  %.4f  %.4f   %.2e      %.2e  %.3f    %.3f   %.4f (%.4f)   %.4f        %.2f" % (
            o['f'], o['t'], o['d'], o['p'], o['det_solid_dev'], o['W_solid_mean'], o['bend_frac'], o['W_solid_max'],
            o['det_void_min'], o['det_void_pred'], o['det_collar_min'], o['gradmax']))
        assert o['det_void_min'] > 0 and o['det_collar_min'] > 0
        assert o['det_solid_dev'] < 5e-2 and abs(o['det_void_min'] - o['det_void_pred']) < 2e-3
# scaling of the solid determinant error with l/L and of the bend fraction with omega
print("scaling at f=0.85, t=0.95:")
for l in [1 / 40000, 1 / 400000, 1 / 4000000]:
    o = run(0.85, 0.95, l=l); print("   l=%.2e: max|det-1| on solid = %.2e" % (l, o['det_solid_dev']))
for om in [0.1, 0.05, 0.025]:
    o = run(0.85, 0.95, om=om); print("   omega=%.3f: bend fraction = %.3f, <W> on solid = %.2e" % (om, o['bend_frac'], o['W_solid_mean']))
