"""Binary laminate trees of rotated copies of one crystal, with exact reverse-mode gradients.

A complete binary tree of depth d has 2^d leaves (rotated crystals, unnormalised quaternions)
and 2^d-1 internal nodes (layer normal n in R^3, fraction theta=sigmoid(tau) of the second child).
Objective: f(A)= s * e:A^eps e + (t/5) Tr(D A^eta), an upper bound for the support constant
H_{eps,eta}(s,t) of the isotropic region (A is an exact effective tensor of a finite-rank laminate).
"""
import numpy as np
from elas import KB, e_h, J6, D6

# constant tensors
UB = np.zeros((3, 6, 3))          # U(n) = sum_i n_i UB[i]; column k = vec(n (.) e_k)
for i in range(3):
    for k in range(3):
        M = np.zeros((3, 3)); M[i, k] += 0.5; M[k, i] += 0.5
        UB[i, :, k] = np.einsum('Iab,ab->I', KB, M)

NQ = np.zeros((4, 4, 3, 3))       # R = q_a q_b NQ[a,b] / |q|^2
def _fill():
    import itertools
    # R entries as quadratic forms in (w,x,y,z)
    def add(i, j, terms):
        for (a, b, c) in terms:
            NQ[a, b, i, j] += c / 2; NQ[b, a, i, j] += c / 2
    w, x, y, z = 0, 1, 2, 3
    add(0, 0, [(w, w, 1), (x, x, 1), (y, y, -1), (z, z, -1)])
    add(1, 1, [(w, w, 1), (x, x, -1), (y, y, 1), (z, z, -1)])
    add(2, 2, [(w, w, 1), (x, x, -1), (y, y, -1), (z, z, 1)])
    add(0, 1, [(x, y, 2), (z, w, -2)]); add(1, 0, [(x, y, 2), (z, w, 2)])
    add(0, 2, [(x, z, 2), (y, w, 2)]);  add(2, 0, [(x, z, 2), (y, w, -2)])
    add(1, 2, [(y, z, 2), (x, w, -2)]); add(2, 1, [(y, z, 2), (x, w, 2)])
_fill()

def leaves_forward(q, C):
    s = np.einsum('ma,ma->m', q, q)
    R = np.einsum('ma,mb,abij->mij', q, q, NQ) / s[:, None, None]
    rho = np.einsum('Iij,mik,Jkl,mjl->mIJ', KB, R, KB, R, optimize=True)
    A = np.einsum('mIK,KL,mJL->mIJ', rho, C, rho, optimize=True)
    return A, (R, rho, s)

def leaves_backward(q, C, cache, G):
    R, rho, s = cache
    Z = 2 * np.einsum('mIK,mKL,LJ->mIJ', G, rho, C, optimize=True)      # df/drho
    dR = 2 * np.einsum('mIJ,Iab,mbc,Jcd->mad', Z, KB, R, KB, optimize=True)
    # R = N/s
    dq = 2 * np.einsum('mij,mb,abij->ma', dR, q, NQ, optimize=True) / s[:, None]
    dq -= 2 * q * (np.einsum('mij,mij->m', dR, R) / s)[:, None]
    return dq

def node_forward(A1, A2, th, n):
    U = np.einsum('mi,iIk->mIk', n, UB)
    th1 = 1 - th; th2 = th
    Dl = A1 - A2
    At = th2[:, None, None] * A1 + th1[:, None, None] * A2
    P = np.einsum('mIk,mIJ,mJl->mkl', U, At, U, optimize=True)
    Q = np.einsum('mIk,mIJ->mkJ', U, Dl)
    S = np.linalg.solve(P, Q)
    c = th1 * th2
    A = th1[:, None, None] * A1 + th2[:, None, None] * A2 - c[:, None, None] * np.einsum('mkI,mkJ->mIJ', Q, S)
    A = 0.5 * (A + np.transpose(A, (0, 2, 1)))
    return A, (U, Dl, At, Q, S, c)

def node_backward(A1, A2, th, n, cache, G):
    U, Dl, At, Q, S, c = cache
    th1 = 1 - th; th2 = th
    GP = np.einsum('mkI,mIJ,mlJ->mkl', S, G, S, optimize=True)
    GQ = np.einsum('mkI,mIJ->mkJ', S, G)
    UGQ = np.einsum('mIk,mkJ->mIJ', U, GQ)
    UGPU = np.einsum('mIk,mkl,mJl->mIJ', U, GP, U, optimize=True)
    symUGQ = UGQ + np.transpose(UGQ, (0, 2, 1))
    c3 = c[:, None, None]
    dA1 = th1[:, None, None] * G - c3 * symUGQ + c3 * th2[:, None, None] * UGPU
    dA2 = th2[:, None, None] * G + c3 * symUGQ + c3 * th1[:, None, None] * UGPU
    QtS = np.einsum('mkI,mkJ->mIJ', Q, S)
    dth = (np.einsum('mIJ,mIJ->m', G, A2 - A1) - (1 - 2 * th) * np.einsum('mIJ,mIJ->m', G, QtS)
           + c * np.einsum('mkl,mIk,mIJ,mJl->m', GP, U, A1 - A2, U, optimize=True))
    dU = -2 * c3 * np.einsum('mIJ,mkJ->mIk', Dl, GQ) + 2 * c3 * np.einsum('mIJ,mJk,mkl->mIl', At, U, GP, optimize=True)
    dn = np.einsum('mIk,iIk->mi', dU, UB)
    return dA1, dA2, dth, dn

class Tree:
    def __init__(self, C, depth):
        self.C = C; self.d = depth
        self.nl = 2 ** depth; self.nn = 2 ** depth - 1
        self.np_ = 4 * self.nl + 4 * self.nn

    def unpack(self, x):
        q = x[:4 * self.nl].reshape(self.nl, 4)
        n = x[4 * self.nl:4 * self.nl + 3 * self.nn].reshape(self.nn, 3)
        tau = x[4 * self.nl + 3 * self.nn:]
        return q, n, tau

    def forward(self, x):
        q, n, tau = self.unpack(x)
        th = 1 / (1 + np.exp(-tau))
        A, lc = leaves_forward(q, self.C)
        caches = []; levels = [A]
        off = 0
        for lev in range(self.d):
            m = A.shape[0] // 2
            A1 = A[0::2]; A2 = A[1::2]
            A, cch = node_forward(A1, A2, th[off:off + m], n[off:off + m])
            caches.append((A1, A2, off, m, cch)); off += m
        return A[0], (lc, caches, th)

    def backward(self, x, cache, G):
        q, n, tau = self.unpack(x)
        lc, caches, th = cache
        dn = np.zeros_like(n); dtau = np.zeros_like(tau)
        G = G[None]
        for (A1, A2, off, m, cch) in reversed(caches):
            dA1, dA2, dth, dnn = node_backward(A1, A2, th[off:off + m], n[off:off + m], cch, G)
            dn[off:off + m] = dnn
            dtau[off:off + m] = dth * th[off:off + m] * (1 - th[off:off + m])
            Gn = np.empty((2 * m, 6, 6)); Gn[0::2] = dA1; Gn[1::2] = dA2
            G = Gn
        dq = leaves_backward(q, self.C, lc, G)
        return np.concatenate([dq.ravel(), dn.ravel(), dtau])

def objective(A, s, t, eps, eta):
    """f and df/dA for f = s e:A^eps e + (t/5) Tr(D A^eta)."""
    f = 0.0; G = np.zeros((6, 6))
    if eps > 0 and eta > 0:
        N = s * J6 + (t / 5) * D6
        return np.sum(N * A), N
    Ai = np.linalg.inv(A)
    if eps > 0:
        f += s * (e_h @ A @ e_h); G += s * J6
    else:
        f += s * (e_h @ Ai @ e_h); G -= s * Ai @ J6 @ Ai
    if eta > 0:
        f += (t / 5) * np.sum(D6 * A); G += (t / 5) * D6
    else:
        f += (t / 5) * np.sum(D6 * Ai); G -= (t / 5) * Ai @ D6 @ Ai
    return f, G

def lbfgs(fg, x0, maxit=2000, m=20, tol=1e-12, verbose=False):
    x = x0.copy(); f, g = fg(x)
    S = []; Y = []
    for it in range(maxit):
        d = -g.copy(); al = []
        for s_, y_ in reversed(list(zip(S, Y))):
            rho = 1.0 / (y_ @ s_); a = rho * (s_ @ d); al.append((a, rho, s_, y_)); d -= a * y_
        if S:
            d *= (S[-1] @ Y[-1]) / (Y[-1] @ Y[-1])
        for a, rho, s_, y_ in reversed(al):
            b = rho * (y_ @ d); d += (a - b) * s_
        gd = g @ d
        if gd > -1e-16 * (1 + abs(f)):
            d = -g; gd = g @ d; S = []; Y = []
            if -gd < tol ** 2:
                break
        step = 1.0 if S else min(1.0, 1.0 / (np.linalg.norm(g) + 1e-30))
        ok = False
        for _ in range(40):
            xn = x + step * d
            fn, gn = fg(xn)
            if np.isfinite(fn) and fn <= f + 1e-4 * step * gd:
                ok = True; break
            step *= 0.5
        if not ok:
            if S:
                S = []; Y = []; continue
            break
        s_ = xn - x; y_ = gn - g
        if s_ @ y_ > 1e-14 * np.linalg.norm(s_) * np.linalg.norm(y_):
            S.append(s_); Y.append(y_)
            if len(S) > m:
                S.pop(0); Y.pop(0)
        if abs(f - fn) < tol * (1 + abs(f)) and it > 20:
            x, f, g = xn, fn, gn
            break
        x, f, g = xn, fn, gn
        if verbose and it % 100 == 0:
            print(it, f)
    return x, f

def optimise(C, depth, s, t, eps, eta, seed, maxit=3000, x0=None):
    rng = np.random.default_rng(seed)
    T = Tree(C, depth)
    if x0 is None:
        x0 = rng.normal(size=T.np_)
        x0[4 * T.nl + 3 * T.nn:] = rng.normal(size=T.nn) * 0.5
    def fg(x):
        A, cache = T.forward(x)
        f, G = objective(A, s, t, eps, eta)
        return f, T.backward(x, cache, G)
    x, f = lbfgs(fg, x0, maxit=maxit)
    return x, f, T

if __name__ == "__main__":
    from elas import cubic, laminate, rot6, quat_rot
    C = cubic(1, 1, 0.5)
    rng = np.random.default_rng(0)
    # check forward against the Phi-coordinate formula, and gradient against finite differences
    T = Tree(C, 2)
    x = rng.normal(size=T.np_)
    A, cache = T.forward(x)
    q, n, tau = T.unpack(x); th = 1 / (1 + np.exp(-tau))
    L = [rot6(quat_rot(qq / np.linalg.norm(qq))) @ C @ rot6(quat_rot(qq / np.linalg.norm(qq))).T for qq in q]
    B0 = laminate([L[0], L[1]], [1 - th[0], th[0]], n[0]); B1 = laminate([L[2], L[3]], [1 - th[1], th[1]], n[1])
    B = laminate([B0, B1], [1 - th[2], th[2]], n[2])
    print("forward check:", np.abs(A - B).max())
    for (eps, eta) in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        f, G = objective(A, 0.7, 1.3, eps, eta)
        g = T.backward(x, cache, G)
        gfd = np.zeros_like(x)
        for i in range(len(x)):
            xp = x.copy(); xp[i] += 1e-6; xm = x.copy(); xm[i] -= 1e-6
            gfd[i] = (objective(T.forward(xp)[0], 0.7, 1.3, eps, eta)[0] - objective(T.forward(xm)[0], 0.7, 1.3, eps, eta)[0]) / 2e-6
        print("grad check", eps, eta, np.abs(g - gfd).max())
