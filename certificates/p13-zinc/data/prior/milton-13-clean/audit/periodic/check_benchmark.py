"""Independent floating-point recomputation of Astra's finite-contrast trial energy.

No Fourier coefficient of the texture is used: the strain trial is evaluated in real space
(phase plane t = (B1.x, B2.x)) and the energy is integrated cell by cell with Gauss-Legendre
quadrature.  The crystal is C = diag(1,1,1,1/2,1/2,1/2) (Kelvin), i.e.
    eps : C_R : eps = ( |eps|^2 + sum_a ((R e_a).eps (R e_a))^2 ) / 2 .
The cell with table index (j,k) is centred at phases (j/N, k/N).
Usage: python3 -I -B check_benchmark.py TRIAL.json [gauss_points] [shift1 shift2]
"""
import json, sys
from pathlib import Path
import numpy as np

path = Path(sys.argv[1])
G = int(sys.argv[2]) if len(sys.argv) > 2 else 12
shift = (float(sys.argv[3]), float(sys.argv[4])) if len(sys.argv) > 4 else (0.0, 0.0)
trial = json.loads(path.read_text())
tex = json.loads((path.parent / trial["texture"]).read_text())
N = tex["size"]
B = np.array(tex["reciprocal_basis"], dtype=float)          # rows B1, B2
pd = float(trial["potential_denominator"])
rad = trial["frequency_radius"]

def rot(q):
    w, x, y, z = (float(v) for v in q)
    s = w*w + x*x + y*y + z*z
    return np.array([[w*w+x*x-y*y-z*z, 2*(x*y-z*w), 2*(x*z+y*w)],
                     [2*(x*y+z*w), w*w-x*x+y*y-z*z, 2*(y*z-x*w)],
                     [2*(x*z-y*w), 2*(y*z+x*w), w*w-x*x-y*y+z*z]]) / s

R = np.array([rot(q) for q in tex["quaternions"]]).reshape(N, N, 3, 3)   # [j,k] <-> (t1,t2)
assert np.allclose(np.einsum('jkab,jkcb->jkac', R, R), np.eye(3))

# six mean strains: e_l e_l - I/3 (l=0,1,2), sym(e_i e_j) for (1,2),(0,2),(0,1)
pairs = [(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]
wl = [1, 1, 1, 2, 2, 2]
X = np.zeros((6, 3, 3))
for l, (i, j) in enumerate(pairs):
    if i == j:
        X[l] = -np.eye(3) / 3; X[l, i, i] += 1
    else:
        X[l, i, j] = X[l, j, i] = 0.5
# check that sum_l wl X_l (x) X_l is the deviatoric projector
P = sum(w * np.einsum('ij,kl->ijkl', x, x) for w, x in zip(wl, X))
I4 = 0.5 * (np.einsum('ik,jl->ijkl', np.eye(3), np.eye(3)) + np.einsum('il,jk->ijkl', np.eye(3), np.eye(3)))
Dev = I4 - np.einsum('ij,kl->ijkl', np.eye(3), np.eye(3)) / 3
assert np.allclose(P, Dev)

# Fourier coefficients of the fluctuating strains: eps_hat(u,v) = sym(n (x) w)/pd, n = u B1 + v B2
side = 2 * rad + 1
ehat = np.zeros((6, side, side, 3, 3), dtype=complex)
for u, v, vals in trial["modes"]:
    n = u * B[0] + v * B[1]
    for l in range(6):
        w = np.array(vals[6*l:6*l+6], dtype=float)
        wc = w[0::2] + 1j * w[1::2]
        e = (np.outer(n, wc) + np.outer(wc, n)) / (2 * pd)
        ehat[l, u + rad, v + rad] = e
        ehat[l, -u + rad, -v + rad] = e.conj()

g, gw = np.polynomial.legendre.leggauss(G)
g = g / 2; gw = gw / 2                                   # nodes on [-1/2,1/2], weights sum to 1
t1 = ((np.arange(N)[:, None] + g[None, :]) / N).ravel() + shift[0]     # N*G points
t2 = ((np.arange(N)[:, None] + g[None, :]) / N).ravel() + shift[1]
freq = np.arange(-rad, rad + 1)
A1 = np.exp(2j * np.pi * np.outer(freq, t1))             # side x NG
A2 = np.exp(2j * np.pi * np.outer(freq, t2))
W2 = (np.outer(gw, gw)[None, :, None, :] * np.ones((N, 1, N, 1))).reshape(N*G, N*G) / N**2
Rfull = np.repeat(np.repeat(R, G, axis=0), G, axis=1)    # NG x NG x 3 x 3
total = 0.0; ident = 0.0; voigt = 0.0; Ls = QJ = QT = QI = 0.0
for l in range(6):
    eps = np.einsum('up,uvij,vq->pqij', A1, ehat[l], A2, optimize=True)
    assert abs(eps.imag).max() < 1e-9
    eps = eps.real + X[l]
    sq = np.einsum('pqij,pqij->pq', eps, eps)
    ax = np.einsum('pqia,pqij,pqja->pqa', Rfull, eps, Rfull, optimize=True)
    dens = 0.5 * (sq + (ax**2).sum(-1))
    total += wl[l] * (W2 * dens).sum()
    ident += wl[l] * (W2 * sq).sum()
    ax0 = np.einsum('pqia,ij,pqja->pqa', Rfull, X[l], Rfull, optimize=True)
    voigt += wl[l] * (W2 * 0.5 * ((X[l]**2).sum() + (ax0**2).sum(-1))).sum()
    F = eps - X[l]
    axF = np.einsum('pqia,pqij,pqja->pqa', Rfull, F, Rfull, optimize=True)
    Ls += wl[l] * (W2 * (ax0 * axF).sum(-1)).sum()
    QJ += wl[l] * (W2 * np.einsum('pqii->pq', F)**2).sum() / 3
    QT += wl[l] * (W2 * (axF**2).sum(-1)).sum()
    QI += wl[l] * (W2 * np.einsum('pqij,pqij->pq', F, F)).sum()
    # mean of the strain must be X_l
    assert np.allclose((W2[:, :, None, None] * eps).sum((0, 1)), X[l], atol=1e-12)
print("Gauss points per cell and direction:", G, " shift:", shift)
print("constant-strain value (must be 7/20):  %.15f" % (voigt / 10))
print("trial value  sum_l w_l <eps:C:eps>/10 :  %.15f" % (total / 10))
print("all-cubic constants:  L = %.12f   Q_J = %.12f   Q_d = %.12f   Q_o = %.12f" % (-Ls, QJ, QT - QJ, QI - QT))
a, d, o = 1.0, 1.0, 0.5
print("benchmark from constants, t = 1: %.15f ; optimised t: %.15f" % (
    (5*(2*d+3*o)/5 + 2*(d-o)*Ls + a*QJ + d*(QT-QJ) + o*(QI-QT))/10,
    (2*d+3*o)/10 - (d-o)**2*Ls**2/(10*(a*QJ + d*(QT-QJ) + o*(QI-QT)))))
