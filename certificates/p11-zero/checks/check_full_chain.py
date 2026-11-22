"""One complete multi-level instance of the smooth construction, in 50-digit
arithmetic (double precision cannot hold the scales).

Root: unit square with boundary values t*x.  Levels, each with its own cut-off
and collar inside the inner polygon of its parent:
  P   pairing of two copies of the grain turned by +-45 degrees (one level),
  3   thick plates / core,
  h   the two mirrored kinds of band in the core,
  2   60-degree plates / gaps,
  1   folding sheets in the gaps: coarse wave (wavelength L) + sheet pitch l,
followed by the constant matrix L_1 = t D_1^{-1}.
Every wavelength is 1/NW of its parent's width and every collar 1/10 of it,
so the sheet pitch is about 1e-16 of the root.

For random sample points the gradient is taken by central differences inside
one stripe of every level.  Checked for each (f, t):
  * the map is t*x on the boundary of the root;
  * det > 0 at every sample, collars of all levels included;
  * thick plates and 60-degree plates: gradient is L_1 times a rotation
    (energy = that of L_1 alone);
  * sheets: det = 1 up to O(l/(omega L)), energy small away from the turns;
  * void between sheets: det equals (d-p)/(1-p), and the area-weighted mean of
    det over all samples equals t^2 (the mean deformation is tI).
Run: python3 check_full_chain.py        (about one minute)
"""
import random
from mpmath import mp, mpf, sqrt, floor, atan2, cos, sin, pi
mp.dps = 50
random.seed(4)
Q3 = sqrt(mpf(3)) / 2
NW = 160            # wavelength = parent width / NW at every level
COL = mpf(1) / 10   # collar = parent width / 10
OM = mpf(1) / 20    # smoothing fraction of the coarse wave
NL = 2000           # sheet pitch = OM * L / NL

def Sstep(x):
    if x <= -1: return mpf(0)
    if x >= 1: return mpf(1)
    return mpf(1) / 2 + mpf(15) / 16 * (x - 2 * x ** 3 / 3 + x ** 5 / 5)
def S2(x):
    xc = min(max(x, mpf(-1)), mpf(1))
    return (xc + 1) / 2 + mpf(15) / 16 * (xc ** 2 / 2 - xc ** 4 / 6 + xc ** 6 / 30 - mpf(11) / 30) + max(x - 1, mpf(0))
def ramp(d, width):
    return Sstep(2 * d / width - 1)
def frac(x):
    return x - floor(x)
def saw(x, p):
    f = frac(x)
    return (1 - p) * f if f < p else (1 - p) * p - p * (f - p)
def tri(x):
    f = frac(x)
    return f if f < mpf(1) / 2 else 1 - f
def mat(a, b, c, d): return ((a, b), (c, d))
def mv(M, v): return (M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1])
def mm(A, B): return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def tr_(M): return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))
def rot(th): return mat(cos(th), -sin(th), sin(th), cos(th))
def dot(u, v): return u[0] * v[0] + u[1] * v[1]
def det(M): return M[0][0] * M[1][1] - M[0][1] * M[1][0]

def kinematics(f, t):
    f1, f2 = f / 3, 2 * f / 3
    p3 = (f - f2) / (1 - f2); p2 = (f2 - f1) / (1 - f1)
    c = (t * t - p3) / (1 - p3); u = sqrt(1 - Q3 * Q3 * c * c); a = (u - mpf(1) / 2) / Q3
    K = dict(f1=f1, p2=p2, p3=p3, c=c, a=a)
    for sg in (1, -1):
        v = (mpf(1) / 2, sg * Q3); w = (mpf(1) / 2, -sg * Q3)
        B = mat(1, sg * a, 0, c); Bv = mv(B, v)
        cs, sn = dot(Bv, v), Bv[1] * v[0] - Bv[0] * v[1]
        R = mat(cs, -sn, sn, cs)
        H = tuple(tuple((B[i][j] - p2 * R[i][j]) / (1 - p2) for j in range(2)) for i in range(2))
        nv = (-v[1], v[0]); n = (-w[1], w[0])
        h, k = mv(H, w), mv(H, n)
        A2, B2, C2 = dot(k, k), 2 * dot(h, k), dot(h, h) - 1
        disc = max(B2 * B2 - 4 * A2 * C2, mpf(0))
        gp, gm = (-B2 + sqrt(disc)) / (2 * A2), (-B2 - sqrt(disc)) / (2 * A2)
        thm = mpf(1) / 2 if gp - gm < mpf(10) ** -30 else gp / (gp - gm)
        RH = tuple(tuple(R[i][j] - H[i][j] for j in range(2)) for i in range(2))
        K[sg] = dict(v=v, w=w, nv=nv, n=n, R=R, H=H, h=h, k=k, gp=gp, gm=gm, thm=thm, b2=mv(RH, nv),
                     d=h[0] * k[1] - h[1] * k[0])
    return K

def grain_fluct(xi, d_root, width, K):
    """fluctuation of the grain map (grain map minus D0*xi) at local point xi; d_root = distance function value
    to the boundary of the grain's root polygon, width = its width.  Returns (fluct, key)."""
    p3, p2, f1, c, a = K['p3'], K['p2'], K['f1'], K['c'], K['a']
    l3 = width / NW; col3 = COL * width
    z3 = xi[1] / l3; fr3 = frac(z3)
    fx = mpf(0); fy = l3 * ramp(d_root, col3) * saw(z3, p3) * (1 - c)
    if d_root < col3: return (fx, fy), ('exc3', floor(z3), fr3 < p3)
    if fr3 < p3: return (fx, fy), ('plate3', floor(z3))
    W = (1 - p3) * l3; ylo = (floor(z3) + p3) * l3
    d_core = min(xi[1] - ylo, ylo + W - xi[1], d_root - col3)
    lh = W / NW; colh = COL * W
    zh = (xi[1] - ylo) / lh; frh = frac(zh); sg = 1 if frh < mpf(1) / 2 else -1
    fx += lh * ramp(d_core, colh) * tri(zh) * a
    if d_core < colh: return (fx, fy), ('exch', floor(z3), floor(zh), sg)
    Tb = lh / 2; blo = ylo + (floor(zh) + (0 if sg > 0 else mpf(1) / 2)) * lh
    d_band = min(xi[1] - blo, blo + Tb - xi[1], d_core - colh)
    Ks = K[sg]; l2 = Tb / NW; col2 = COL * Tb
    z2 = dot(xi, Ks['nv']) / l2; fr2 = frac(z2)
    am = l2 * ramp(d_band, col2) * saw(z2, p2)
    fx += am * Ks['b2'][0]; fy += am * Ks['b2'][1]
    if d_band < col2: return (fx, fy), ('exc2', floor(z3), floor(zh), sg, floor(z2), fr2 < p2)
    if fr2 < p2: return (fx, fy), ('plate2', floor(z3), floor(zh), sg, floor(z2))
    g = (1 - p2) * l2
    d_gap = min((fr2 - p2) * l2, (1 - fr2) * l2, d_band - col2)
    colc = COL * g; colf = COL * g; L = g / NW; lp = OM * L / NL
    s = dot(xi, Ks['w']); z = dot(xi, Ks['n'])
    xf = frac(s / L); thm = Ks['thm']
    a0, b0 = thm / 2, 1 - thm / 2                      # upper root on [a0, b0), lower root elsewhere; zero mean
    m = Sstep((xf - a0) / OM) - Sstep((xf - b0) / OM)
    gam = Ks['gm'] + (Ks['gp'] - Ks['gm']) * m
    Mprim = OM * (S2((xf - a0) / OM) - S2((xf - b0) / OM)) - OM * (S2(-a0 / OM) - S2(-b0 / OM))
    Gam = Ks['gm'] * xf + (Ks['gp'] - Ks['gm']) * Mprim
    h, k = Ks['h'], Ks['k']
    ps = (h[0] + gam * k[0], h[1] + gam * k[1]); pn = dot(ps, ps)
    bs = (-ps[1] / pn - k[0], ps[0] / pn - k[1])
    ff = frac(z / lp)
    psi = ff if ff < f1 else f1 - (f1 / (1 - f1)) * (ff - f1)
    cc = L * ramp(d_gap, colc) * Gam; cf = lp * ramp(d_gap - colc, colf) * psi
    fx += cc * k[0] + cf * bs[0]; fy += cc * k[1] + cf * bs[1]
    base = (floor(z3), floor(zh), sg, floor(z2), floor(z / lp), ff < f1)
    if d_gap < colc + colf: return (fx, fy), ('exc1',) + base
    return (fx, fy), (('sheet' if ff < f1 else 'void'),) + base

def build(f, t):
    K = kinematics(f, t)
    a_, b_ = mpf(1), t * t
    ap = sqrt((a_ * a_ + b_ * b_) / 2); bp = a_ * b_ / ap; s = (a_ * a_ - b_ * b_) / (2 * ap)
    om = atan2(a_ - b_, a_ + b_)
    D0 = mat(a_, 0, 0, b_)
    Qp, Qm = rot(pi / 4), rot(-pi / 4)
    Ap = mm(rot(-om), mm(Qp, mm(D0, tr_(Qp)))); Am = mm(rot(om), mm(Qm, mm(D0, tr_(Qm))))
    assert abs(Ap[0][0] - ap) < mpf(10) ** -40 and abs(Ap[1][0]) < mpf(10) ** -40 and abs(Am[0][0] - ap) < mpf(10) ** -40
    sp = Ap[0][1]                                      # +s or -s
    assert abs(abs(sp) - s) < mpf(10) ** -40 and abs(Am[0][1] + sp) < mpf(10) ** -40 and abs(Ap[1][1] - bp) < mpf(10) ** -40
    OutP = mm(rot(-om), Qp); OutM = mm(rot(om), Qm)    # output rotation times local-to-global rotation
    lP = mpf(1) / NW; colP = COL
    Lfin = mat(t / ap, 0, 0, t / bp)                   # L_1 = t D_1^{-1}
    def ymap(x):
        d_sq = min(x[0], 1 - x[0], x[1], 1 - x[1])
        zP = x[1] / lP; frP = frac(zP); first = frP < mpf(1) / 2
        yx = ap * x[0] + lP * ramp(d_sq, colP) * tri(zP) * sp
        yy = bp * x[1]
        if d_sq < colP:
            key = ('excP', floor(zP), first)
        else:
            T = lP / 2; ylo = (floor(zP) + (0 if first else mpf(1) / 2)) * lP
            d_root = min(x[1] - ylo, ylo + T - x[1], d_sq - colP)
            Qloc, Out = (Qp, OutP) if first else (Qm, OutM)
            xi = mv(tr_(Qloc), x)
            fl, key = grain_fluct(xi, d_root, T, K)
            g = mv(Out, fl); yx += g[0]; yy += g[1]
            key = key + (floor(zP), first)
        out = mv(Lfin, (yx, yy))
        return out, key
    return ymap, K, Lfin

def run(f, t, nsamp):
    f, t = mpf(f), mpf(t)
    ymap, K, Lfin = build(f, t)
    # boundary values
    bd = mpf(0)
    for _ in range(200):
        r = mpf(random.random()); side = random.randrange(4)
        x = [(r, mpf(0)), (r, mpf(1)), (mpf(0), r), (mpf(1), r)][side]
        y, _k = ymap(x); bd = max(bd, abs(y[0] - t * x[0]), abs(y[1] - t * x[1]))
    wL = (Lfin[0][0] ** 2 + Lfin[1][1] ** 2 - 2)        # energy function of L_1 alone
    eps = mpf(10) ** -24
    stats = {}; detsum = mpf(0); nok = 0; mindet = mpf(10)
    dv = [(K[sg]['d'] - K['f1']) / (1 - K['f1']) for sg in (1, -1)]
    for _ in range(nsamp):
        x = (mpf(random.random()), mpf(random.random()))
        y0, key = ymap(x); cols = []; ok = True
        for j in range(2):
            e = (eps, mpf(0)) if j == 0 else (mpf(0), eps)
            yp, kp = ymap((x[0] + e[0], x[1] + e[1])); ym, km = ymap((x[0] - e[0], x[1] - e[1]))
            if kp != key or km != key: ok = False; break
            cols.append(((yp[0] - ym[0]) / (2 * eps), (yp[1] - ym[1]) / (2 * eps)))
        if not ok: continue
        G = ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))
        dG = det(G); q = sum(G[i][j] ** 2 for i in range(2) for j in range(2)) - 2
        lab = key[0]; st = stats.setdefault(lab, dict(n=0, dmin=mpf(10), dmax=mpf(-10), qsum=mpf(0), qmax=mpf(-10)))
        st['n'] += 1; st['dmin'] = min(st['dmin'], dG); st['dmax'] = max(st['dmax'], dG); st['qsum'] += q; st['qmax'] = max(st['qmax'], q)
        detsum += dG; nok += 1; mindet = min(mindet, dG)
    print("f=%.2f t=%.3f: boundary err %.1e; samples used %d of %d; min det %.4f; mean det %.4f (t^2 = %.4f); energy function of L_1: %.2e" % (
        float(f), float(t), float(bd), nok, nsamp, float(mindet), float(detsum / nok), float(t * t), float(wL)))
    for lab in ['plate3', 'plate2', 'sheet', 'void', 'exc1', 'exc2', 'exch', 'exc3', 'excP']:
        if lab in stats:
            st = stats[lab]
            solid = lab in ('plate3', 'plate2', 'sheet')
            print("    %-7s area %.3f  det in [%.5f, %.5f]%s" % (lab, st['n'] / nok, float(st['dmin']), float(st['dmax']),
                  "  |F|^2-2: mean %.3e, max %.3e" % (float(st['qsum'] / st['n']), float(st['qmax'])) if solid else ""))
    print("    predicted void det (d-p)/(1-p): %.5f" % float(dv[0]))
    assert bd < mpf(10) ** -40 and mindet > 0
    for lab in ('plate3', 'plate2'):
        st = stats[lab]
        assert abs(st['dmin'] - 1) < mpf(10) ** -12 and abs(st['dmax'] - 1) < mpf(10) ** -12
        assert abs(st['qmax'] - wL) < mpf(10) ** -10 + 4 * abs(wL)      # rigid leaf: gradient = L_1 * rotation
    if 'sheet' in stats:
        assert abs(stats['sheet']['dmin'] - 1) < 0.05 and abs(stats['sheet']['dmax'] - 1) < 0.05
    if 'void' in stats:
        assert abs(stats['void']['dmin'] - dv[0]) < 0.03 and abs(stats['void']['dmax'] - dv[0]) < 0.03
    assert abs(detsum / nok - t * t) < 0.03

if __name__ == "__main__":
    print("full chain: pairing (1 level) -> thick plates -> mirrored bands -> 60-degree plates -> folding sheets; 50 digits")
    for f, lam in [("0.6", "0.8"), ("0.85", "0.95")]:
        for t in ["1", str((1 + float(lam)) / 2), lam]:
            run(f, t, 6000)
    print("full-chain check passed")
