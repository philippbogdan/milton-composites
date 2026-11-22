"""Second-order laminate trees for cubic crystals: maximise
   W(tree) = sum over nodes of  w_node * theta(1-theta) * Tr(Delta Gamma_B(n) Delta),
Delta = difference of the mean markers of the two branches, leaves = rotated copies of K0.
Then  b_min <= p - h^2 W/5 + O(h^3), i.e.  gamma_lam(r) >= W/|K|^2.  Exact reverse-mode gradient."""
import sys
sys.path.insert(0, '../scripts')
import numpy as np
from elas import J6, D6
from lamtree import UB, leaves_forward, leaves_backward, lbfgs
from so2 import K0, ghat

def node_fwd(m1, m2, c1, c2, th, n, B):
    U = np.einsum('mi,iIk->mIk', n, UB)
    P = np.einsum('mIk,IJ,mJl->mkl', U, B, U, optimize=True)
    Pi = np.linalg.inv(P)
    D = m1 - m2
    Y = np.einsum('mIJ,mJk->mIk', D, U)
    G = np.einsum('mIk,mIl->mkl', Y, Y)                 # Y^T Y
    e = np.einsum('mkl,mlk->m', Pi, G)
    c = th * (1 - th) * e + (1 - th) * c1 + th * c2
    m = (1 - th)[:, None, None] * m1 + th[:, None, None] * m2
    return m, c, (U, Pi, D, Y, G, e)

def node_bwd(m1, m2, c1, c2, th, n, B, cache, dm, dc):
    U, Pi, D, Y, G, e = cache
    dc1 = dc * (1 - th); dc2 = dc * th
    de = dc * th * (1 - th)
    dth = dc * ((1 - 2 * th) * e - c1 + c2) + np.einsum('mIJ,mIJ->m', dm, m2 - m1)
    YPi = np.einsum('mIk,mkl->mIl', Y, Pi)
    dD = 2 * de[:, None, None] * np.einsum('mIl,mJl->mIJ', YPi, U)
    dD = 0.5 * (dD + np.transpose(dD, (0, 2, 1)))      # markers are symmetric matrices
    dm1 = (1 - th)[:, None, None] * dm + dD
    dm2 = th[:, None, None] * dm - dD
    PGP = np.einsum('mkl,mln,mnp->mkp', Pi, G, Pi, optimize=True)
    dU = 2 * de[:, None, None] * (np.einsum('mJI,mJl->mIl', D, YPi) - np.einsum('IJ,mJk,mkl->mIl', B, U, PGP, optimize=True))
    dn = np.einsum('mIk,iIk->mi', dU, UB)
    return dm1, dm2, dc1, dc2, dth, dn

class SOTree:
    def __init__(self, depth, r):
        self.d = depth; self.nl = 2 ** depth; self.nn = self.nl - 1
        self.np_ = 4 * self.nl + 4 * self.nn
        self.B = (1.0 / r - 2.0) * J6 + D6
    def unpack(self, x):
        nl, nn = self.nl, self.nn
        return x[:4 * nl].reshape(nl, 4), x[4 * nl:4 * nl + 3 * nn].reshape(nn, 3), x[4 * nl + 3 * nn:]
    def fg(self, x, want_grad=True):
        q, n, tau = self.unpack(x)
        th = 1 / (1 + np.exp(-tau))
        m, lc = leaves_forward(q, K0)
        c = np.zeros(self.nl)
        caches = []; off = 0
        for lev in range(self.d):
            k = m.shape[0] // 2
            m1, m2, c1, c2 = m[0::2], m[1::2], c[0::2], c[1::2]
            m, c, cch = node_fwd(m1, m2, c1, c2, th[off:off + k], n[off:off + k], self.B)
            caches.append((m1, m2, c1, c2, off, k, cch)); off += k
        W = c[0]; mean = m[0]
        if not want_grad:
            return W, mean
        dm = np.zeros((1, 6, 6)); dc = np.ones(1)
        dn = np.zeros_like(n); dtau = np.zeros_like(tau)
        for (m1, m2, c1, c2, off, k, cch) in reversed(caches):
            dm1, dm2, dc1, dc2, dth, dnn = node_bwd(m1, m2, c1, c2, th[off:off + k], n[off:off + k], self.B, cch, dm, dc)
            dn[off:off + k] = dnn; dtau[off:off + k] = dth * th[off:off + k] * (1 - th[off:off + k])
            dm = np.empty((2 * k, 6, 6)); dm[0::2] = dm1; dm[1::2] = dm2
            dc = np.empty(2 * k); dc[0::2] = dc1; dc[1::2] = dc2
        dq = leaves_backward(q, K0, lc, dm)
        return W, np.concatenate([dq.ravel(), dn.ravel(), dtau])

def optimise(depth, r, seed, maxit=4000, x0=None):
    T = SOTree(depth, r)
    rng = np.random.default_rng(seed)
    if x0 is None:
        x0 = rng.normal(size=T.np_)
    def f(x):
        W, g = T.fg(x)
        return -W, -g
    x, fv = lbfgs(f, x0, maxit=maxit)
    W, mean = T.fg(x, want_grad=False)
    return W / np.sum(K0 * K0), x, np.sum(mean * mean) / np.sum(K0 * K0)

if __name__ == "__main__":
    T = SOTree(3, 0.29); rng = np.random.default_rng(0); x = rng.normal(size=T.np_)
    W, g = T.fg(x); v = rng.normal(size=T.np_); h = 1e-6
    print("grad check:", (T.fg(x + h * v, False)[0] - T.fg(x - h * v, False)[0]) / (2 * h), g @ v)
    # two-leaf check against direct formula
    from so2 import Krot, q as qform
    T1 = SOTree(1, 0.29); x = rng.normal(size=T1.np_); qq, nn, tau = T1.unpack(x); th = 1 / (1 + np.exp(-tau[0]))
    print("two-leaf check:", T1.fg(x, False)[0], th * (1 - th) * qform(nn[0] / np.linalg.norm(nn[0]), Krot(qq[0]) - Krot(qq[1]), 0.29))
