"""Independent real-space evaluation of the full Gram matrix of the six trial strains and of the (F) root.

G_ab = < E_a : C_R : E_b >  by Gauss-Legendre quadrature on every phase cell (no texture Fourier coefficient is used);
majorant  A_bar = a J + D B G B D  (Kelvin, B = diag(1,1,1,sqrt2,sqrt2,sqrt2));  root (F) with normal n:
   x solves  q x^2 - l x - z = 0,  z = Tr[D (A - A Gam A)],  l = 2 Tr[D Gam A] - 5,  q = Tr[D Gam],
   Gam = U (U^T A U)^-1 U^T,  U the 6x3 matrix of symmetrised products n (.) e_k;   mu <= x/2.
Usage: python3 -I -B check_gram.py TRIAL.json [gauss_points] [n1 n2 n3]"""
import json, sys
from pathlib import Path
import numpy as np
path = Path(sys.argv[1]); Gq = int(sys.argv[2]) if len(sys.argv) > 2 else 5
nrm = np.array([float(v) for v in sys.argv[3:6]]) if len(sys.argv) > 5 else np.array([1.0, -1.0, -1.0])
trial = json.loads(path.read_text()); tex = json.loads((path.parent / trial["texture"]).read_text())
N = tex["size"]; Bv = np.array(tex["reciprocal_basis"], dtype=float); pd = float(trial["potential_denominator"]); rad = trial["frequency_radius"]
def rot(q):
    w, x, y, z = (float(v) for v in q); s = w*w + x*x + y*y + z*z
    return np.array([[w*w+x*x-y*y-z*z, 2*(x*y-z*w), 2*(x*z+y*w)], [2*(x*y+z*w), w*w-x*x+y*y-z*z, 2*(y*z-x*w)],
                     [2*(x*z-y*w), 2*(y*z+x*w), w*w-x*x-y*y+z*z]]) / s
R = np.array([rot(q) for q in tex["quaternions"]]).reshape(N, N, 3, 3)
pairs = [(0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1)]
X = np.zeros((6, 3, 3))
for l, (i, j) in enumerate(pairs):
    if i == j:
        X[l] = -np.eye(3) / 3; X[l, i, i] += 1
    else:
        X[l, i, j] = X[l, j, i] = 0.5
side = 2 * rad + 1
ehat = np.zeros((6, side, side, 3, 3), dtype=complex)
for u, v, vals in trial["modes"]:
    n = u * Bv[0] + v * Bv[1]
    for l in range(6):
        w = np.array(vals[6*l:6*l+6], dtype=float); wc = w[0::2] + 1j * w[1::2]
        e = (np.outer(n, wc) + np.outer(wc, n)) / (2 * pd)
        ehat[l, u + rad, v + rad] = e; ehat[l, -u + rad, -v + rad] = e.conj()
g, gw = np.polynomial.legendre.leggauss(Gq); g = g / 2; gw = gw / 2
freq = np.arange(-rad, rad + 1)
t = ((np.arange(N)[:, None] + g[None, :]) / N).ravel()
A1 = np.exp(2j * np.pi * np.outer(freq, t))
wq = (gw[None, :] * np.ones((N, 1))).ravel() / N
Gram = np.zeros((6, 6))
# process the first phase coordinate in slabs of cells to bound the memory
for j in range(N):
    sl = slice(j * Gq, (j + 1) * Gq)
    eps = np.einsum('up,luvij,vq->lpqij', A1[:, sl], ehat, A1, optimize=True).real + X[:, None, None]
    Rr = np.repeat(R[j], Gq, axis=0)                       # (N*Gq) x 3 x 3 along the second coordinate
    ax = np.einsum('qia,lpqij,qja->lpqa', Rr, eps, Rr, optimize=True)
    W = wq[sl][:, None] * wq[None, :]
    Gram += 0.5 * (np.einsum('pq,apqij,bpqij->ab', W, eps, eps, optimize=True) + np.einsum('pq,apqc,bpqc->ab', W, ax, ax, optimize=True))
np.set_printoptions(precision=13, linewidth=200)
print("Gauss points per cell and direction:", Gq)
print("Gram matrix G_ab = <E_a : C_R : E_b>:"); print(Gram)
wl = np.array([1, 1, 1, 2, 2, 2.0])
print("trace/10 = sum_a w_a G_aa / 10 = %.15f" % (wl @ np.diag(Gram) / 10))
# Kelvin machinery written out independently
s2 = np.sqrt(2.0)
def kel(M): return np.array([M[0, 0], M[1, 1], M[2, 2], s2 * M[1, 2], s2 * M[0, 2], s2 * M[0, 1]])
e = np.array([1, 1, 1, 0, 0, 0]) / np.sqrt(3); J = np.outer(e, e); D = np.eye(6) - J
B = np.diag([1, 1, 1, s2, s2, s2])
Abar = 1.0 * J + D @ B @ Gram @ B @ D
n = nrm / np.linalg.norm(nrm)
U = np.array([kel(0.5 * (np.outer(n, np.eye(3)[k]) + np.outer(np.eye(3)[k], n))) for k in range(3)]).T
Gam = U @ np.linalg.inv(U.T @ Abar @ U) @ U.T
z = np.sum(D * (Abar - Abar @ Gam @ Abar)); l = 2 * np.sum(D * (Gam @ Abar)) - 5; qq = np.sum(D * Gam)
x = (l + np.sqrt(l * l + 4 * qq * z)) / (2 * qq)
print("root (F) with normal", nrm, ": mu <= %.15f" % (x / 2))
