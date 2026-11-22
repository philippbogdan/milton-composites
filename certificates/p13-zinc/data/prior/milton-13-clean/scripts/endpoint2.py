"""Attainable shear intervals at the EXACT Hill bulks, from a parametrised family of hydrostatically
uniform pre-laminates.

Voigt side: every lamination keeps the uniform hydrostatic strain exact, i.e. the two hydrostatic
stress responses Sigma_i = mat(A_i e) satisfy (Sigma_1 - Sigma_2) n = 0.
Reuss side: uniform hydrostatic stress, (strain responses) E_1 - E_2 = n (.) v.
Twin node: second child = half-turn image of the first about an axis w; then Sigma_1 - Sigma_2 is
+-2 (w (x) u + u (x) w), u = P_w^perp Sigma w, so n = w x u (Voigt) or n = w (Reuss) is exact for
every fraction.  Two swap twins (Avellaneda-Milton / CONSTRUCTIONS.md) then make the response
isotropic: L(w,theta) e = aV e  (or L^-1 e = e/aR).  Free trees of rotated L's keep the exact bulk.
"""
from pathlib import Path
import numpy as np, sys, pickle, time
from multiprocessing import Pool
from elas import laminate, rot6, to_mat, e_h, D6, hill
from lamtree import NQ, KB, node_forward, node_backward, lbfgs, objective
from froot import froot_objective

def resp(M, side):
    return to_mat((M if side > 0 else np.linalg.inv(M)) @ e_h)

def halfturn(w):
    w = w / np.linalg.norm(w)
    return 2 * np.outer(w, w) - np.eye(3)

def twin(M, w, theta, side):
    w = w / np.linalg.norm(w)
    Q = rot6(halfturn(w))
    Sg = resp(M, side)
    u = Sg @ w - (w @ Sg @ w) * w
    if side > 0:
        n = np.cross(w, u)
        if np.linalg.norm(n) < 1e-12:
            n = np.cross(w, [1.0, 0.3, 0.2])
    else:
        n = w
    return laminate([M, Q @ M @ Q.T], [1 - theta, theta], n)

def twoswap(M, side):
    Sg = resp(M, side)
    x, U = np.linalg.eigh(Sg)
    d = x.mean()
    if x[2] - x[0] > 1e-13:
        w = (U[:, 0] + U[:, 2]) / np.sqrt(2)
        M = twin(M, w, (d - x[0]) / (x[2] - x[0]), side) if side < 0 else \
            laminate([M, rot6(halfturn(w)) @ M @ rot6(halfturn(w)).T], [1 - (d - x[0]) / (x[2] - x[0]), (d - x[0]) / (x[2] - x[0])], U[:, 1])
        Sg = resp(M, side)
        x2, U2 = np.linalg.eigh(Sg)
        # the two eigenvalues different from d
        idx = np.argsort(np.abs(x2 - d))            # idx[0] closest to d
        i1, i2 = idx[1], idx[2]
        if abs(x2[i1] - x2[i2]) > 1e-13:
            w = (U2[:, i1] + U2[:, i2]) / np.sqrt(2)
            if side > 0:
                M = laminate([M, rot6(halfturn(w)) @ M @ rot6(halfturn(w)).T], [0.5, 0.5], U2[:, idx[0]])
            else:
                M = twin(M, w, 0.5, side)
    return M

def leafmat(C, p, side):
    """p = (w1,w2,w3,tau): twin of the crystal about w with fraction sigmoid(tau), then two swaps."""
    th = 1 / (1 + np.exp(-p[3]))
    return twoswap(twin(C, p[:3], th, side), side)

def leafmat_grad(C, p, side, h=1e-6):
    L0 = leafmat(C, p, side)
    dL = np.zeros((4, 6, 6))
    for k in range(4):
        pp = p.copy(); pp[k] += h; pm = p.copy(); pm[k] -= h
        dL[k] = (leafmat(C, pp, side) - leafmat(C, pm, side)) / (2 * h)
    return L0, dL

class ETree:
    def __init__(self, C, side, depth, root):
        self.C, self.side, self.d, self.root = C, side, depth, root
        self.nl = 2 ** depth; self.nn = self.nl - 1
        self.np_ = 8 * self.nl + 4 * self.nn + (3 if root == 'F' else 0)
    def unpack(self, x):
        nl, nn = self.nl, self.nn
        q = x[:4 * nl].reshape(nl, 4); p = x[4 * nl:8 * nl].reshape(nl, 4)
        n = x[8 * nl:8 * nl + 3 * nn].reshape(nn, 3); tau = x[8 * nl + 3 * nn:8 * nl + 4 * nn]
        return q, p, n, tau, x[8 * nl + 4 * nn:]
    def tensor(self, x):
        return self.fg(x, eta=1, want_grad=False)[2]
    def fg(self, x, eta, want_grad=True):
        q, p, n, tau, nr = self.unpack(x)
        nl = self.nl
        Ls = np.zeros((nl, 6, 6)); dLs = np.zeros((nl, 4, 6, 6))
        for i in range(nl):
            if want_grad:
                Ls[i], dLs[i] = leafmat_grad(self.C, p[i], self.side)
            else:
                Ls[i] = leafmat(self.C, p[i], self.side)
        s = np.einsum('ma,ma->m', q, q)
        R = np.einsum('ma,mb,abij->mij', q, q, NQ) / s[:, None, None]
        rho = np.einsum('Iij,mik,Jkl,mjl->mIJ', KB, R, KB, R, optimize=True)
        A = np.einsum('mIK,mKL,mJL->mIJ', rho, Ls, rho, optimize=True)
        th = 1 / (1 + np.exp(-tau))
        caches = []; off = 0
        for lev in range(self.d):
            m = A.shape[0] // 2
            A1 = A[0::2]; A2 = A[1::2]
            A, cch = node_forward(A1, A2, th[off:off + m], n[off:off + m])
            caches.append((A1, A2, off, m, cch)); off += m
        Ar = A[0]
        if self.root == 'F':
            g, G, dnr, (xJ, xD) = froot_objective(Ar, nr, 0.0, 1.0, 1, eta)
            bval = xD
        else:
            g, G = objective(Ar, 0.0, 5.0, 1, eta)
            bval = g if eta > 0 else 1 / g
            dnr = np.zeros(0)
        if not want_grad:
            return g, None, Ar, bval
        dn = np.zeros_like(n); dtau = np.zeros_like(tau)
        G = G[None]
        for (A1, A2, off, m, cch) in reversed(caches):
            dA1, dA2, dth, dnn = node_backward(A1, A2, th[off:off + m], n[off:off + m], cch, G)
            dn[off:off + m] = dnn; dtau[off:off + m] = dth * th[off:off + m] * (1 - th[off:off + m])
            Gn = np.empty((2 * m, 6, 6)); Gn[0::2] = dA1; Gn[1::2] = dA2; G = Gn
        Z = 2 * np.einsum('mIK,mKL,mLJ->mIJ', G, rho, Ls, optimize=True)
        dR = 2 * np.einsum('mIJ,Iab,mbc,Jcd->mad', Z, KB, R, KB, optimize=True)
        dq = 2 * np.einsum('mij,mb,abij->ma', dR, q, NQ, optimize=True) / s[:, None]
        dq -= 2 * q * (np.einsum('mij,mij->m', dR, R) / s)[:, None]
        GL = np.einsum('mIK,mIJ,mJL->mKL', rho, G, rho, optimize=True)
        dp = np.einsum('mKL,mkKL->mk', GL, dLs)
        return g, np.concatenate([dq.ravel(), dp.ravel(), dn.ravel(), dtau, dnr]), Ar, bval

def run(args):
    C, side, depth, root, eta, seed = args
    rng = np.random.default_rng(seed)
    T = ETree(C, side, depth, root)
    x0 = rng.normal(size=T.np_)
    try:
        x, f = lbfgs(lambda x: T.fg(x, eta)[:2], x0, maxit=1500)
        g, _, Ar, bval = T.fg(x, eta, want_grad=False)
        dev = np.abs(Ar @ e_h - (e_h @ Ar @ e_h) * e_h).max()
        return side, depth, root, eta, seed, bval, e_h @ Ar @ e_h, dev, x
    except Exception as ex:
        return side, depth, root, eta, seed, np.nan, np.nan, np.nan, None

if __name__ == "__main__":
    from crystals import CRYSTALS
    name = sys.argv[1]
    C0 = CRYSTALS[name](); sc = np.linalg.eigvalsh(C0).max(); C = C0 / sc
    aV, aR, bV, bR = hill(C)
    # gradient self-check
    T = ETree(C, 1, 1, 'F'); x = np.random.default_rng(0).normal(size=T.np_)
    g, gr, _, _ = T.fg(x, 1)
    v = np.random.default_rng(1).normal(size=T.np_); h = 1e-5
    print("grad check:", (T.fg(x + h * v, 1, False)[0] - T.fg(x - h * v, 1, False)[0]) / (2 * h), gr @ v, flush=True)
    depths = [int(v) for v in sys.argv[2].split(',')]; seeds = int(sys.argv[3])
    jobs = [(C, side, d, root, eta, s) for side in (1, -1) for d in depths for root in 'PF' for eta in (1, -1) for s in range(seeds)]
    with Pool(30) as p:
        res = p.map(run, jobs, chunksize=1)
    pickle.dump(dict(C=C, scale=sc, res=res), (Path(__file__).parent / f'endpoint2_{name}.pkl').open('wb'))
    for side in (1, -1):
        a0 = aV if side > 0 else aR
        rr = [r for r in res if r[0] == side and np.isfinite(r[5])]
        lo = min(r[5] for r in rr if r[3] == 1); hi = max(r[5] for r in rr if r[3] == -1)
        print(f"{name} exact {'Voigt' if side>0 else 'Reuss'} bulk k={a0/3*sc:.6f}: attainable m in [{lo/2*sc:.6f}, {hi/2*sc:.6f}]  max bulk dev {max(abs(r[6]-a0) for r in rr):.1e}, eigvec dev {max(r[7] for r in rr):.1e}")
        for d in depths:
            for root in 'PF':
                l = min(r[5] for r in rr if r[3] == 1 and r[1] == d and r[2] == root)
                hh = max(r[5] for r in rr if r[3] == -1 and r[1] == d and r[2] == root)
                print(f"     depth {d} root {root}: [{l/2*sc:.6f}, {hh/2*sc:.6f}]")
