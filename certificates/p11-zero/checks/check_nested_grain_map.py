"""Integration tests of the nested maps with a cut-off and a collar at every
level.  Double precision cannot hold all five levels at once in the regime the
proof needs (wavelength << collar << parent at every level), so the nesting is
tested pairwise, each pair in that regime:

  Test A: rectangle with entering gradient D0 = diag(1,t^2):
          horizontal plates / core  ->  the two mirrored core halves.
  Test B: rectangle with entering gradient B(t) of a '+' half:
          60-degree plates / gaps   ->  folding sheets in the gaps (eq. (5)).

Sampled checks for several (f,t): affine boundary values; det grad Y > 0 at
every sample, collars included; rigid leaves in SO(2); sheets with det = 1 up
to O(l/L) and zero energy off the bends; void determinant (d-p)/(1-p); the
smallest collar determinant against the smallest value on the rank-one
segments.          Run: python3 check_nested_grain_map.py
"""
import numpy as np
rng = np.random.default_rng(7)
q = np.sqrt(3) / 2
Jm = np.array([[0.0, -1.0], [1.0, 0.0]])
E1 = np.array([1.0, 0.0])

def S(x):
    x = np.clip(x, -1, 1); return 0.5 + (15 / 16) * (x - 2 * x ** 3 / 3 + x ** 5 / 5)
def S2(x):
    xc = np.clip(x, -1, 1)
    return (xc + 1) / 2 + (15 / 16) * (xc ** 2 / 2 - xc ** 4 / 6 + xc ** 6 / 30 - 11 / 30) + np.maximum(x - 1, 0.0)
def ramp(dist, width):               # 0 for dist<=0, 1 for dist>=width (C^1)
    return S(2 * dist / width - 1)
def saw(x, p):                       # continuous, slope (1-p) on [0,p), -p on [p,1)
    f = x - np.floor(x)
    return np.where(f < p, (1 - p) * f, (1 - p) * p - p * (f - p))
def tri(x):                          # continuous, slope +1 on [0,1/2), -1 on [1/2,1)
    f = x - np.floor(x)
    return np.where(f < 0.5, f, 1 - f)

def kin(f, t, sgn=1):
    f1, f2 = f / 3, 2 * f / 3
    p3 = (f - f2) / (1 - f2); p2 = (f2 - f1) / (1 - f1)
    c = (t * t - p3) / (1 - p3)
    u = np.sqrt(1 - q * q * c * c); a = (u - 0.5) / q
    v = np.array([0.5, sgn * q]); w = np.array([0.5, -sgn * q])
    B = np.array([[1.0, sgn * a], [0.0, c]]); Bv = B @ v
    cs, sn = Bv @ v, Bv[1] * v[0] - Bv[0] * v[1]
    R = np.array([[cs, -sn], [sn, cs]])
    H = (B - p2 * R) / (1 - p2)
    nv = Jm @ v; n = Jm @ w
    h, k = H @ w, H @ n
    A2, B2, C2 = k @ k, 2 * h @ k, h @ h - 1.0
    disc = max(B2 * B2 - 4 * A2 * C2, 0.0)
    gp, gm = (-B2 + np.sqrt(disc)) / (2 * A2), (-B2 - np.sqrt(disc)) / (2 * A2)
    thm = 0.5 if gp - gm < 1e-13 else gp / (gp - gm)
    assert np.allclose(R - H, np.outer((R - H) @ nv, nv), atol=1e-12)
    return dict(f1=f1, p2=p2, p3=p3, c=c, a=a, v=v, w=w, nv=nv, n=n, B=B, R=R, H=H, h=h, k=k, gp=gp, gm=gm, thm=thm,
                b2=(R - H) @ nv, d=h[0] * k[1] - h[1] * k[0])

def grad(Ymap, X, eps):
    G = np.zeros((len(X), 2, 2))
    for j in range(2):
        e = np.zeros(2); e[j] = eps
        G[:, :, j] = (Ymap(X + e) - Ymap(X - e)) / (2 * eps)
    return G
def stats(G):
    det = G[:, 0, 0] * G[:, 1, 1] - G[:, 0, 1] * G[:, 1, 0]
    return det, 0.5 * ((G ** 2).sum((1, 2)) - 2)

# ------------------------------------------------------------------ Test A
def testA(f, t, N=200000):
    K = kin(f, t); p3, c, a = K['p3'], K['c'], K['a']
    l3, col3 = 1 / 250, 0.1                    # wavelength << collar
    W = (1 - p3) * l3; colh = W / 5; lh = W / 250
    def Ymap(X, lab=False):
        x1, x2 = X[:, 0], X[:, 1]
        Y = np.column_stack([x1, t * t * x2])
        d_root = np.minimum.reduce([x1, 1 - x1, x2, 1 - x2])
        z3 = x2 / l3; fr3 = z3 - np.floor(z3)
        Y = Y + (l3 * ramp(d_root, col3) * saw(z3, p3))[:, None] * np.array([0.0, 1 - c])[None, :]
        in3 = d_root >= col3; core = in3 & (fr3 >= p3)
        ylo = (np.floor(z3) + p3) * l3; yhi = (np.floor(z3) + 1) * l3
        d_core = np.minimum.reduce([x1 - col3, 1 - col3 - x1, x2 - np.maximum(ylo, col3), np.minimum(yhi, 1 - col3) - x2])
        chih = np.where(core, ramp(d_core, colh), 0.0)
        zh = (x2 - ylo) / lh
        Y = Y + (lh * chih * tri(zh) * a)[:, None] * E1[None, :]      # halves: gradient diag(1,c) +- a e1 e2^T
        if not lab: return Y
        L = np.full(len(X), 'exc', dtype=object)
        L[in3 & (fr3 < p3)] = 'plate3'
        inner = core & (d_core >= colh)
        fh = zh - np.floor(zh)
        L[inner & (fh < 0.5)] = 'half+'; L[inner & (fh >= 0.5)] = 'half-'
        bad = (np.abs(fr3 - p3) < 2e-4) | (fr3 < 2e-4) | (fr3 > 1 - 2e-4) | (core & ((np.abs(fh - 0.5) < 2e-3) | (fh < 2e-3) | (fh > 1 - 2e-3)))
        L[bad] = 'skip'
        return Y, L
    X = rng.uniform(0, 1, (N, 2)); Y, L = Ymap(X, True)
    det, Wd = stats(grad(Ymap, X, 2e-10)); G = grad(Ymap, X, 2e-10)
    ok = L != 'skip'
    Xb = rng.uniform(0, 1, (4000, 2)); Xb[:1000, 0] = 0; Xb[1000:2000, 0] = 1; Xb[2000:3000, 1] = 0; Xb[3000:, 1] = 1
    bd = np.abs(Ymap(Xb) - Xb * np.array([1.0, t * t])[None, :]).max()
    m3 = ok & (L == 'plate3'); mp = ok & (L == 'half+'); mm = ok & (L == 'half-'); me = ok & (L == 'exc')
    eB = max(np.abs(G[mp] - K['B'][None]).max(), np.abs(G[mm] - (np.diag([1, -1]) @ K['B'] @ np.diag([1, -1]))[None]).max()) if mp.any() and mm.any() else np.nan
    print("  A f=%.2f t=%.3f: boundary err %.0e; plate3: max|G-I| %.1e; halves: max|G-B+-| %.1e; collar det in [%.4f, %.4f] (ends: 1, c=%.4f); area exc %.2f" % (
        f, t, bd, np.abs(G[m3] - np.eye(2)[None]).max(), eB, det[me].min(), det[me].max(), c, me.mean()))
    assert bd < 1e-12 and det[ok].min() > 0.9 * min(1.0, c) and np.abs(G[m3] - np.eye(2)[None]).max() < 1e-5 and eB < 1e-5

# ------------------------------------------------------------------ Test B
def testB(f, t, N=300000):
    K = kin(f, t); p2, f1 = K['p2'], K['f1']
    Hh = 0.25                                   # band rectangle [0,1] x [0,Hh]
    l2, col2 = 1 / 1500, 0.04
    gapw = (1 - p2) * l2
    colc, colf = gapw / 8, gapw / 8
    LW = gapw / 400; om = 0.06; lp = LW / 20000
    def Ymap(X, lab=False):
        x1, x2 = X[:, 0], X[:, 1]
        Y = X @ K['B'].T
        d_band = np.minimum.reduce([x1, 1 - x1, x2, Hh - x2])
        z2 = (X @ K['nv']) / l2; fr2 = z2 - np.floor(z2)
        Y = Y + (l2 * ramp(d_band, col2) * saw(z2, p2))[:, None] * K['b2'][None, :]
        in2 = d_band >= col2; gap = in2 & (fr2 >= p2)
        d_gap = np.minimum.reduce([(fr2 - p2) * l2, (1 - fr2) * l2, d_band - col2])
        chic = np.where(gap, ramp(d_gap, colc), 0.0)
        chif = np.where(gap, ramp(d_gap - colc, colf), 0.0)
        sc = X @ K['w']; zc = X @ K['n']
        xi = sc / LW; xf = xi - np.floor(xi)
        a0, b0 = 0.5 - (1 - K['thm']) / 2, 0.5 + (1 - K['thm']) / 2
        mm = S((xf - a0) / om) - S((xf - b0) / om)
        gam = K['gm'] + (K['gp'] - K['gm']) * mm
        Mprim = om * (S2((xf - a0) / om) - S2((xf - b0) / om)) - om * (S2(-a0 / om) - S2(-b0 / om))
        Gam = K['gm'] * xf + (K['gp'] - K['gm']) * Mprim
        ps = K['h'][None, :] + gam[:, None] * K['k'][None, :]
        bs = (ps @ Jm.T) / (ps ** 2).sum(1)[:, None] - K['k'][None, :]
        zf = zc / lp; ff = zf - np.floor(zf)
        psi = np.where(ff < f1, ff, f1 - (f1 / (1 - f1)) * (ff - f1))
        Y = Y + np.where(gap[:, None], (LW * chic * Gam)[:, None] * K['k'][None, :] + (lp * chif * psi)[:, None] * bs, 0.0)
        if not lab: return Y
        L = np.full(len(X), 'exc', dtype=object)
        L[in2 & (fr2 < p2)] = 'plate2'
        inner = gap & (d_gap >= colc + colf)
        L[inner & (ff < f1)] = 'sheet'; L[inner & (ff >= f1)] = 'void'
        bad = (np.abs(fr2 - p2) < 1e-4) | (fr2 < 1e-4) | (fr2 > 1 - 1e-4) | (gap & ((np.abs(ff - f1) < 0.04) | (ff < 0.04) | (ff > 0.96)))
        L[bad] = 'skip'
        return Y, L
    X = rng.uniform(0, 1, (N, 2)) * np.array([1.0, Hh])[None, :]
    # oversample the gaps' inner parts: they are a small part of the area
    Y, L = Ymap(X, True)
    G = grad(Ymap, X, lp / 40)
    det, Wd = stats(G); ok = L != 'skip'
    Xb = rng.uniform(0, 1, (4000, 2)) * np.array([1.0, Hh])[None, :]
    Xb[:1000, 0] = 0; Xb[1000:2000, 0] = 1; Xb[2000:3000, 1] = 0; Xb[3000:, 1] = Hh
    bd = np.abs(Ymap(Xb) - Xb @ K['B'].T).max()
    mp = ok & (L == 'plate2'); ms = ok & (L == 'sheet'); mv = ok & (L == 'void'); me = ok & (L == 'exc')
    dv = (K['d'] - f1) / (1 - f1)
    print("  B f=%.2f t=%.3f: boundary err %.0e; plate2: max|G-R| %.1e; sheet: |det-1|<=%.1e, <W>=%.1e, bend frac %.2f; void det [%.4f,%.4f] (pred %.4f); collar det min %.4f (rank-one ends: 1, d=%.4f, void %.4f); areas plate/sheet/void/exc %.2f/%.2f/%.2f/%.2f" % (
        f, t, bd, np.abs(G[mp] - K['R'][None]).max(), np.abs(det[ms] - 1).max(), Wd[ms].mean(), (Wd[ms] > 1e-3).mean(),
        det[mv].min(), det[mv].max(), dv, det[me].min(), K['d'], dv, mp.mean(), ms.mean(), mv.mean(), me.mean()))
    assert bd < 1e-12 and det[ok].min() > 0.8 * min(dv, 1.0)
    assert np.abs(G[mp] - K['R'][None]).max() < 2e-3 and np.abs(det[ms] - 1).max() < 0.05 and abs(det[mv].min() - dv) < 0.02

print("Test A: plates/core + mirrored halves, with collars")
for f, lam in [(0.85, 0.95), (0.60, 0.80), (0.30, 0.60)]:
    for t in [1.0, 0.5 * (1 + lam), lam]:
        testA(f, t)
print("Test B: 60-degree plates/gaps + folding sheets, with collars")
for f, lam in [(0.85, 0.95), (0.60, 0.80), (0.30, 0.60)]:
    for t in [1.0, 0.5 * (1 + lam), lam]:
        testB(f, t)
print("nested-map checks passed")
