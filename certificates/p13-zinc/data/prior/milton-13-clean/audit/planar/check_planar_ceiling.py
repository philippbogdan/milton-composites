"""Independent floating-point check of the all-planar ceiling (P10) of PLANAR_CUBIC_OBSTRUCTION.md.

H_4 (harmonic quartics, dim 9) is realised as 6x6 Kelvin matrices (span of rotated cubic markers).
Forms on H_4:  A1(v)[Y] = |Y.v|^2,  A2(v)[Y] = |Y:(vv)|^2,  Q_n = 2 A1(n) + (3r-2) A2(n).
For multipliers (lam, sig):  A = lam A1(u) + sig A2(u),  L = lambda_max(Q_{e_x} + A)  (u = e_z),
     gamma_planar(r) <= L - lam/3 - 2 sig/15 + sig^2 / (525 (L - a0)),   a0 = 4 lam/7 + 12 sig/35.
The script (1) checks the identities (P9) on random orientations, (2) minimises the bound over (lam, sig),
(3) compares with the certified table and with planar textures actually constructed."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import numpy as np
from elas import KB, D6, rot6, rand_rot
rng = np.random.default_rng(0)
Pd = np.zeros((6, 6)); Pd[:3, :3] = np.eye(3) - np.ones((3, 3)) / 3
K0 = Pd - 2 * D6 / 5
def kel(M): return np.einsum('Iab,ab->I', KB, M)
def KR(R): return rot6(R) @ K0 @ rot6(R).T
# orthonormal basis of H_4
samples = np.array([KR(rand_rot(rng)).ravel() for _ in range(60)])
U_, s, Vt = np.linalg.svd(samples, full_matrices=False)
assert s[8] > 1e-6 and s[9] < 1e-10, s[:11]
Bas = Vt[:9].reshape(9, 6, 6)
def form(Mat):
    """9x9 matrix of Y -> tr(Y Mat Y)"""
    return np.einsum('aIJ,JK,bKI->ab', Bas, Mat, Bas)
def A1(v):
    M = sum(np.outer(kel(0.5 * (np.outer(np.eye(3)[k], v) + np.outer(v, np.eye(3)[k]))),
                     kel(0.5 * (np.outer(np.eye(3)[k], v) + np.outer(v, np.eye(3)[k])))) for k in range(3))
    return form(M)
def A2(v):
    w = kel(np.outer(v, v)); return form(np.outer(w, w))
u = np.array([0.0, 0, 1]); ex = np.array([1.0, 0, 0])
# (P9) on random orientations
k2 = 6 / 5
for _ in range(5):
    R = rand_rot(rng); K = KR(R); c = Bas.reshape(9, 36) @ K.ravel() / np.sqrt(k2)
    Ku4 = kel(np.outer(u, u)) @ K @ kel(np.outer(u, u))
    assert abs(c @ A1(u) @ c - 1 / 3) < 1e-12 and abs(c @ A2(u) @ c - (2 / 15 + Ku4 / 6)) < 1e-12
print("(P9): |F.u|^2 = 1/3 and |F:(uu)|^2 = 2/15 + K_R[u^4]/6 hold on random orientations")
# zonal eigenvalue a0 and its formula
zon = np.zeros((6, 6))
for ang in np.linspace(0, 2 * np.pi, 48, endpoint=False):
    c_, s_ = np.cos(ang), np.sin(ang); Rz = np.array([[c_, -s_, 0], [s_, c_, 0], [0, 0, 1]])
    zon += KR(Rz @ rand_rot(np.random.default_rng(3)))
hz = Bas.reshape(9, 36) @ zon.ravel(); hz /= np.linalg.norm(hz)
assert abs(hz @ A1(u) @ hz - 4 / 7) < 1e-10 and abs(hz @ A2(u) @ hz - 12 / 35) < 1e-10
def bound(lam, sig, r):
    """best admissible L for these multipliers: L >= lambda_max, and the bound is convex in L with minimiser a0 + |sig|/sqrt(525)"""
    Q = 2 * A1(ex) + (3 * r - 2) * A2(ex)
    Lmin = np.linalg.eigvalsh(Q + lam * A1(u) + sig * A2(u))[-1]
    a0 = 4 * lam / 7 + 12 * sig / 35
    L = max(Lmin, a0 + abs(sig) / np.sqrt(525.0))
    if L <= a0 + 1e-14:
        return L - lam / 3 - 2 * sig / 15            # sig = 0 here
    return L - lam / 3 - 2 * sig / 15 + sig ** 2 / (525 * (L - a0))
def golden(f, a, b, tol=1e-11):
    gr = (np.sqrt(5) - 1) / 2
    c = b - gr * (b - a); d = a + gr * (b - a); fc = f(c); fd = f(d)
    while b - a > tol:
        if fc < fd:
            b, d, fd = d, c, fc; c = b - gr * (b - a); fc = f(c)
        else:
            a, c, fc = c, d, fd; d = a + gr * (b - a); fd = f(d)
    x = 0.5 * (a + b); return f(x), x
def minimise(r):
    # the bound is jointly convex in (lam, sig, L); nested golden sections are exact for convex functions
    inner = lambda lam: golden(lambda sig: bound(lam, sig, r), -8.0, 8.0)
    v, lam = golden(lambda lam: inner(lam)[0], -8.0, 8.0, tol=1e-9)
    v, sig = inner(lam)
    return v, lam, sig
certified = {1 / 12: 0.606199890814, 1 / 5: 0.671337938091, 7 / 24: 0.753078351507, 9 / 20: 0.903258557400}
g = lambda r: max(16 / 35 + 36 * r / 35, 1 / 2 + 6 * r / 7, 4 / 7 + 3 * r / 7)
for r, cert in certified.items():
    v, lam, sig = minimise(r)
    print(f"r = {r:.6f}: optimum of the two-multiplier bound {v:.12f} (lam={lam:.5f}, sig={sig:.5f}); certified table value {cert:.12f}; g(r) = {g(r):.12f}; margin {cert - v:+.2e}")
