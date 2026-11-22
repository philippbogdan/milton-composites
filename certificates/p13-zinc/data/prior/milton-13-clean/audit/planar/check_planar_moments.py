"""Independent floating-point evaluation of the complete planar marker-moment ceiling M_pl(r) of
PLANAR_MARKER_MOMENTS.md through its dual, with all material quantities computed from actual rotated markers.

   M_pl(r) = min over y in R^5, s in R with  sum_j y_j P_j >= Q_{e_x}  and  y_0 >= 0  of
             max over orientations of   sum_j y_j p_j + y_0 c_0 (s^2 - 2 s t),
p_j = power of F = K_R/k in angular order j about the plane normal u, t = K_R[u^4], c_0 = 175/48.
Every admissible (y, s) gives an upper bound; orientations enter through the squared direction cosines of u only
(checked below), so the maximum is taken over a fine grid of the simplex."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import numpy as np
from elas import KB, D6, rot6, rand_rot, rot_axis
rng = np.random.default_rng(0)
Pd = np.zeros((6, 6)); Pd[:3, :3] = np.eye(3) - np.ones((3, 3)) / 3
K0 = Pd - 2 * D6 / 5
k2 = 6 / 5
def kel(M): return np.einsum('Iab,ab->I', KB, M)
def KR(R): return rot6(R) @ K0 @ rot6(R).T
samples = np.array([KR(rand_rot(rng)).ravel() for _ in range(60)])
_, sv, Vt = np.linalg.svd(samples, full_matrices=False)
Bas = Vt[:9].reshape(9, 6, 6)
def coords(K): return Bas.reshape(9, 36) @ K.ravel()
u = np.array([0.0, 0, 1]); ex = np.array([1.0, 0, 0])
# generator of rotations about u on H_4 and the projectors on the angular orders
h = 1e-5
g6 = (rot6(rot_axis(u, h)) - rot6(rot_axis(u, -h))) / (2 * h)
Lm = np.array([[np.sum(Bas[a] * (g6 @ Bas[b] - Bas[b] @ g6)) for b in range(9)] for a in range(9)])
X = -Lm @ Lm; X = 0.5 * (X + X.T)
w, V = np.linalg.eigh(X)
P = []
for j in range(5):
    sel = np.abs(w - j * j) < 1e-4
    assert sel.sum() == (1 if j == 0 else 2), (j, w)
    P.append(V[:, sel] @ V[:, sel].T)
def form(Mat): return np.einsum('aIJ,JK,bKI->ab', Bas, Mat, Bas)
def A1(v):
    M = sum(np.outer(kel(0.5 * (np.outer(np.eye(3)[k], v) + np.outer(v, np.eye(3)[k]))),
                     kel(0.5 * (np.outer(np.eye(3)[k], v) + np.outer(v, np.eye(3)[k])))) for k in range(3))
    return form(M)
def A2(v):
    ww = kel(np.outer(v, v)); return form(np.outer(ww, ww))
def rot_with_axis(v):
    """rotation R with R^T u = v (third row v)"""
    v = v / np.linalg.norm(v)
    a = np.cross(v, [0.3, -0.7, 0.2] if abs(v[2]) > 0.9 else [0, 0, 1.0]); a /= np.linalg.norm(a)
    b = np.cross(v, a)
    return np.array([a, b, v])
def atom(sv_):
    R = rot_with_axis(np.sqrt(sv_))
    K = KR(R); c = coords(K) / np.sqrt(k2)
    t = kel(np.outer(u, u)) @ K @ kel(np.outer(u, u))
    return np.array([c @ Pj @ c for Pj in P]), t
# the powers depend on the squared direction cosines only, and Astra's identities hold
for _ in range(4):
    s_ = rng.dirichlet([1, 1, 1]); p, t = atom(s_)
    R2 = rot6(rot_axis(u, rng.uniform(0, 6))) ; 
    v = np.sqrt(s_) * rng.choice([-1, 1], 3)
    K = KR(rot_with_axis(v)); c = coords(K) / np.sqrt(k2); p2 = np.array([c @ Pj @ c for Pj in P])
    z = s_[0]*s_[1] + s_[0]*s_[2] + s_[1]*s_[2]; wq = s_.prod()
    assert np.allclose(p, p2, atol=1e-9)
    assert abs(t - (2/5 - 2*z)) < 1e-9 and abs(p[0] - 175*t*t/48) < 1e-9 and abs(p[2] - (35/3)*(z*z - 3*wq)) < 1e-9
    assert abs(p[1] + p[3] - (20/3)*(z - 4*z*z + 6*wq)) < 1e-9 and abs(p.sum() - 1) < 1e-9
print("angular powers depend on the squared direction cosines only; identities for t, p_0, p_2, p_1+p_3 confirmed")
M = 90
grid = [(i / M, j / M, 1 - (i + j) / M) for i in range(M + 1) for j in range(M + 1 - i)]
At = [atom(np.array(s_)) for s_ in grid]
Pw = np.array([a[0] for a in At]); Tt = np.array([a[1] for a in At])
c0 = 175 / 48
def Phi(y, s, r, Q):
    Y = sum(yj * Pj for yj, Pj in zip(y, P))
    d = max(0.0, np.linalg.eigvalsh(Q - Y)[-1], -y[0])
    yy = y + d
    return np.max(Pw @ yy + yy[0] * c0 * (s * s - 2 * s * Tt))
def nelder_mead(f, x0, step, iters=6000):
    n = len(x0); S = [x0] + [x0 + step * np.eye(n)[i] for i in range(n)]
    F = [f(x) for x in S]
    for _ in range(iters):
        o = np.argsort(F); S = [S[i] for i in o]; F = [F[i] for i in o]
        c = np.mean(S[:-1], axis=0); xr = c + (c - S[-1]); fr = f(xr)
        if fr < F[0]:
            xe = c + 2 * (c - S[-1]); fe = f(xe)
            S[-1], F[-1] = (xe, fe) if fe < fr else (xr, fr)
        elif fr < F[-2]:
            S[-1], F[-1] = xr, fr
        else:
            xc = c + 0.5 * (S[-1] - c); fc = f(xc)
            if fc < F[-1]:
                S[-1], F[-1] = xc, fc
            else:
                S = [S[0]] + [S[0] + 0.5 * (x - S[0]) for x in S[1:]]; F = [F[0]] + [f(x) for x in S[1:]]
    o = np.argmin(F); return S[o], F[o]
ref = {1 / 12: (0.606199890807430, 0.606199890807433), 1 / 5: (0.670850150434638, 0.670850150434641),
       7 / 24: (0.753078351501782, 0.753078351501784), 9 / 20: (0.903258557394155, 0.903258557394158)}
for r, (lo, hi) in ref.items():
    Q = 2 * A1(ex) + (3 * r - 2) * A2(ex)
    f = lambda x: Phi(x[:5], x[5], r, Q)
    best = (None, np.inf)
    for trial in range(6):
        x0 = np.concatenate([np.full(5, np.linalg.eigvalsh(Q)[-1]) + 0.05 * rng.normal(size=5), [0.05 * rng.normal()]])
        x, fv = nelder_mead(f, x0, 0.05)
        x, fv = nelder_mead(f, x, 0.005)
        if fv < best[1]: best = (x, fv)
    x, fv = best
    print(f"r = {r:.6f}: sampled dual objective at my (y, s): {fv:.9f}   Astra's enclosure of M_pl: [{lo:.12f}, {hi:.12f}]   difference {fv - hi:+.2e}", flush=True)

# ---- cross-check of Astra's compact dual witness at r = 1/5 on a much finer set of orientations ----
r = 1 / 5
Q = 2 * A1(ex) + (3 * r - 2) * A2(ex)
y = np.array([66210420262587, 66889793126971, 65904132088541, 67479587059964, 67335747034323]) / 1e14
s = -50947774466 / 1e14
Y = sum(yj * Pj for yj, Pj in zip(y, P))
print("Astra's witness at r = 1/5: smallest eigenvalue of sum_j y_j P_j - Q = %.3e (must be >= 0), y_0 = %.6f" % (np.linalg.eigvalsh(Y - Q)[0], y[0]))
def val(sv_):
    p, t = atom(np.array(sv_)); return p @ y + y[0] * c0 * (s * s - 2 * s * t)
M2 = 400
best = -1
for i in range(M2 + 1):
    for j in range(i, M2 + 1 - i):                 # s1 <= s2 by symmetry
        k_ = M2 - i - j
        if k_ < j: continue                         # s2 <= s3
        v = val((i / M2, j / M2, k_ / M2))
        if v > best: best = v; arg = (i / M2, j / M2, k_ / M2)
print("   maximum over a 400-grid of the simplex: %.12f at s = %s" % (best, np.round(arg, 4)))
# local refinement around the best grid point and along the two special curves
def refine(s0):
    x = np.array(s0[:2]); fbest = val((x[0], x[1], 1 - x.sum())); step = 1e-3
    while step > 1e-9:
        moved = False
        for d in ((step, 0), (-step, 0), (0, step), (0, -step)):
            xn = x + d
            if xn.min() < 0 or xn.sum() > 1: continue
            f = val((xn[0], xn[1], 1 - xn.sum()))
            if f > fbest: fbest, x, moved = f, xn, True
        if not moved: step /= 2
    return fbest
cands = [refine(arg)]
for a in np.linspace(0, 0.5, 2001):
    cands.append(val((a, a, 1 - 2 * a)))
for zc in np.linspace(0, 0.5, 2001):
    cands.append(val((zc, 1 - zc, 0.0)))
print("   after local refinement and a scan of the two curves: max = %.12f   (Astra's certified cap 0.670850150435)" % max(cands))
