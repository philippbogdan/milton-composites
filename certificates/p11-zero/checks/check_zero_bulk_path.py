"""Checks for the path part of ZERO_BULK.md.

(1) Composition identity and bound (Z.2) on random matrices of determinant one.
(2) Lemma F on a sample geometry: unit torus, solid G = complement of a disc of
    radius 0.3; w = grad(phi), Laplace(phi) = gamma - 2 with gamma a narrow
    Gaussian bump of mean 2 at the centre (below 1e-10 on the solid).  Flow Theta_s of
    -w (RK4, exact trigonometric evaluation), Phi_s = exp(-s) Theta_s.
    Checked at sample points of G: det grad Phi_s = 1, and
    w(grad Phi_s)/s^2 -> 2 |e(x+w)|^2  (so the energy is quadratic with the
    linear-elastic coefficient), |F^T F - I| = O(s).
(3) The two-leg path on that geometry with a radial shell cell-motion in one
    square cell of the solid: gradient = F A (frame gradient times cell gradient), determinant one on the solid,
    energy bounded by the three terms of the estimate.
Run: python3 check_zero_bulk_path.py
"""
import numpy as np
rng = np.random.default_rng(11)

# ---------------- (1)
worst_id, worst_bd = 0.0, -np.inf
for _ in range(20000):
    def rnd():
        A = rng.normal(size=(2, 2)) * rng.choice([0.05, 0.5, 2.0])
        A = A + np.eye(2) * rng.choice([1.0, 0.3])
        d = np.linalg.det(A)
        if d < 1e-3: return rnd()
        return A / np.sqrt(d)
    F, G = rnd(), rnd()
    w = lambda X: (X ** 2).sum() - 2
    S = F.T @ F - np.eye(2); B = G @ G.T - np.eye(2)
    cross = np.trace(S @ B)
    worst_id = max(worst_id, abs(w(F @ G) - (w(F) + w(G) + cross)) / (1 + w(F @ G)))
    worst_bd = max(worst_bd, abs(cross) - np.linalg.norm(S, 2) * (w(G) + 2 * np.sqrt(max(w(G), 0))))
print("(1) composition identity: max rel err %.1e; bound violated by at most %.1e (must be <= 0 up to rounding)" % (worst_id, worst_bd))
assert worst_id < 1e-10 and worst_bd < 1e-9

# ---------------- (2)
n = 64
x = np.arange(n) / n
X, Y = np.meshgrid(x, x, indexing='ij')
c0 = np.array([0.5, 0.5]); sig, rvoid = 0.04, 0.3
# Gaussian bump (periodized): spectrally compact, and below 1e-10 at distance 0.3 from the centre,
# so that "gamma = 0 near G" holds to rounding for the solid G = {|x - c0| >= 0.3}
gam = np.zeros_like(X)
for i in (-1, 0, 1):
    for j in (-1, 0, 1):
        gam += np.exp(-((X - c0[0] - i) ** 2 + (Y - c0[1] - j) ** 2) / (2 * sig ** 2))
gam *= 2.0 / gam.mean()
gh = np.fft.fft2(gam - 2.0) / n ** 2
k = np.fft.fftfreq(n, 1.0 / n)
KX, KY = np.meshgrid(k, k, indexing='ij'); K2 = (2 * np.pi) ** 2 * (KX ** 2 + KY ** 2)
with np.errstate(divide='ignore', invalid='ignore'):
    ph = np.where(K2 > 0, -gh / K2, 0.0)
# keep the significant modes for point evaluation
mask = np.abs(ph) * np.sqrt(K2 + 1) > 1e-13
kx, ky, pc = KX[mask], KY[mask], ph[mask]
def wfield(P):                         # P (N,2) -> grad phi at P
    phase = np.exp(2j * np.pi * (np.outer(P[:, 0], kx) + np.outer(P[:, 1], ky)))
    return np.column_stack([np.real(phase @ (2j * np.pi * kx * pc)), np.real(phase @ (2j * np.pi * ky * pc))])
def gradw(P):
    phase = np.exp(2j * np.pi * (np.outer(P[:, 0], kx) + np.outer(P[:, 1], ky)))
    a = -(2 * np.pi) ** 2
    return np.stack([np.stack([np.real(phase @ (a * kx * kx * pc)), np.real(phase @ (a * kx * ky * pc))], 1),
                     np.stack([np.real(phase @ (a * kx * ky * pc)), np.real(phase @ (a * ky * ky * pc))], 1)], 1)
def theta(P, s, steps=16):
    h = s / steps; Q = P.copy()
    for _ in range(steps):
        k1 = -wfield(Q); k2 = -wfield(Q + 0.5 * h * k1); k3 = -wfield(Q + 0.5 * h * k2); k4 = -wfield(Q + h * k3)
        Q = Q + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return Q
def phi_map(P, s): return np.exp(-s) * theta(P, s)
def grad_of(fun, P, eps=1e-5):
    G = np.zeros((len(P), 2, 2))
    for j in range(2):
        e = np.zeros(2); e[j] = eps
        G[:, :, j] = (fun(P + e) - fun(P - e)) / (2 * eps)
    return G
# sample points in the solid
P = rng.uniform(0, 1, (4000, 2)); P = P[np.hypot(P[:, 0] - 0.5, P[:, 1] - 0.5) > rvoid + 0.01][:150]
divw = np.trace(gradw(P), axis1=1, axis2=2)
print("(2) div w + 2 on the solid sample: max |.| = %.1e" % np.abs(divw + 2).max(), flush=True)
E = np.eye(2)[None] + gradw(P); lin = 2 * (E ** 2).sum((1, 2))       # 2|e(x+w)|^2 (grad w symmetric)
print("    s        max|det-1|   mean w/s^2   mean 2|e(x+w)|^2   max|F^T F - I|/s")
for s in [0.02, 0.01, 0.005, 0.0025]:
    Fm = grad_of(lambda Z: phi_map(Z, s), P)
    det = Fm[:, 0, 0] * Fm[:, 1, 1] - Fm[:, 0, 1] * Fm[:, 1, 0]
    wv = (Fm ** 2).sum((1, 2)) - 2
    St = np.einsum('nji,njk->nik', Fm, Fm) - np.eye(2)[None]
    print("    %.4f   %.1e      %.5f      %.5f            %.3f" % (s, np.abs(det - 1).max(), wv.mean() / s ** 2, lin.mean(), np.abs(St).max() / s))
    assert np.abs(det - 1).max() < 1e-7
assert abs(wv.mean() / s ** 2 - lin.mean()) < 0.02 * lin.mean()

# ---------------- (3) two-leg path with one shell cell
s0, lam = 0.01, 0.8
cq, half = np.array([0.15, 0.15]), 0.08            # a square cell inside the solid
r0 = np.sqrt(1 - lam ** 2 / 2)
def gauge(Z): return np.maximum(np.abs(Z[:, 0]), np.abs(Z[:, 1])) / half
def ycell(P, th):                                    # cell-wise motion: shell map in the cell, th*x elsewhere
    Z = P - cq[None]; r = gauge(Z); out = th * P.copy()
    ins = r < 1
    g = np.where(r >= r0, np.sqrt(np.maximum(1 + (r ** 2 - 1) / th ** 2, 0)), (r / r0) * np.sqrt(1 + (r0 ** 2 - 1) / th ** 2))
    out[ins] = th * (cq[None] + (g / np.maximum(r, 1e-300))[:, None] * Z)[ins]
    return out
def ypath(P, th): return th * phi_map(ycell(P, th) / th, s0)
Z = rng.uniform(-half, half, (6000, 2)); rr = gauge(Z)
sel = (rr > r0 + 0.02) & (rr < 0.98) & (np.abs(np.abs(Z[:, 0]) - np.abs(Z[:, 1])) > 0.006)   # shell, off the gauge kinks
Psh = (cq[None] + Z)[sel][:150]
for th in [1.0, 0.9, lam * np.exp(s0)]:
    Fm = grad_of(lambda Q: ypath(Q, th), Psh, eps=2e-6)
    Gm = grad_of(lambda Q: ycell(Q, th), Psh, eps=2e-6)
    F0 = grad_of(lambda Q: phi_map(Q, s0), ycell(Psh, th) / th, eps=2e-6)
    det = Fm[:, 0, 0] * Fm[:, 1, 1] - Fm[:, 0, 1] * Fm[:, 1, 0]
    prod = np.einsum('nij,njk->nik', F0, Gm)
    wF = (F0 ** 2).sum((1, 2)) - 2; wG = (Gm ** 2).sum((1, 2)) - 2; wT = (Fm ** 2).sum((1, 2)) - 2
    Sop = np.array([np.linalg.norm(F0[i].T @ F0[i] - np.eye(2), 2) for i in range(len(F0))])
    slack = wF + wG + Sop * (wG + 2 * np.sqrt(np.maximum(wG, 0))) - wT
    print("(3) theta=%.4f: max|det-1| %.1e; max|grad y - F A| %.1e; mean w: total %.4f, frame %.2e, cell %.4f; min slack of the bound %.1e" % (
        th, np.abs(det - 1).max(), np.abs(Fm - prod).max(), wT.mean(), wF.mean(), wG.mean(), slack.min()))
    assert np.abs(det - 1).max() < 1e-4 and np.abs(Fm - prod).max() < 1e-4 and slack.min() > -1e-4
print("zero-bulk path checks passed")
