"""Self-consistent isotropic root (Astra's construction (F)) on top of a laminate tree.

For an attainable tensor A and a unit normal n in its frame, the isotropic pair (xJ, xD):
   F_P(x) = Tr[P(A-xI)] - Tr[P(A-xI) Gamma_n (A-xI)] = 0,  P=J,D,  Gamma_n=U(U^T A U)^-1 U^T
is attainable in the closure (differential scheme).  Objective g = s xJ^eps + t xD^eta with gradients.
"""
import numpy as np
from elas import J6, D6
from lamtree import UB, Tree, objective, lbfgs

def froot(A, n):
    U = np.einsum('i,iIk->Ik', n, UB)
    P = U.T @ A @ U
    W = U @ np.linalg.inv(P)
    Gam = W @ U.T
    out = []
    for Pi, r in ((J6, 1.0), (D6, 5.0)):
        z = np.sum(Pi * (A - A @ Gam @ A))
        l = 2 * np.sum(Pi * (Gam @ A)) - r
        q = np.sum(Pi * Gam)
        disc = np.sqrt(l * l + 4 * q * z)
        x = (l + disc) / (2 * q)
        M = A - x * np.eye(6)
        K = M @ Pi @ M
        k = W.T @ K @ W
        dA = Pi - (Pi @ M @ Gam + Gam @ M @ Pi) + U @ k @ U.T
        dU = -2 * K @ W + 2 * A @ U @ k
        dn = np.einsum('Ik,iIk->i', dU, UB)
        out.append((x, dA / disc, dn / disc))
    return out

def froot_objective(A, n, s, t, eps, eta):
    (xJ, dAJ, dnJ), (xD, dAD, dnD) = froot(A, n)
    g = s * xJ ** eps + t * xD ** eta
    cJ = s * eps * xJ ** (eps - 1); cD = t * eta * xD ** (eta - 1)
    return g, cJ * dAJ + cD * dAD, cJ * dnJ + cD * dnD, (xJ, xD)

def optimise_F(C, depth, s, t, eps, eta, seed, maxit=4000, x0=None):
    rng = np.random.default_rng(seed)
    T = Tree(C, depth)
    if x0 is None:
        x0 = np.concatenate([rng.normal(size=T.np_), rng.normal(size=3)])
        x0[4 * T.nl + 3 * T.nn:T.np_] *= 0.5
    def fg(x):
        A, cache = T.forward(x[:T.np_])
        g, dA, dn, _ = froot_objective(A, x[T.np_:], s, t, eps, eta)
        return g, np.concatenate([T.backward(x[:T.np_], cache, dA), dn])
    x, f = lbfgs(fg, x0, maxit=maxit)
    A, _ = T.forward(x[:T.np_])
    return x, f, T, froot_objective(A, x[T.np_:], s, t, eps, eta)[3]

if __name__ == "__main__":
    from elas import cubic
    C = cubic(1, 1, 0.5)
    rng = np.random.default_rng(1)
    T = Tree(C, 2); x = rng.normal(size=T.np_); n = rng.normal(size=3)
    A, _ = T.forward(x)
    for (eps, eta) in [(1, 1), (-1, -1), (1, -1)]:
        g, dA, dn, xs = froot_objective(A, n, 0.7, 1.3, eps, eta)
        h = 1e-6; E = rng.normal(size=(6, 6)); E = E + E.T; dv = rng.normal(size=3)
        gp = froot_objective(A + h * E, n + h * dv, 0.7, 1.3, eps, eta)[0]
        gm = froot_objective(A - h * E, n - h * dv, 0.7, 1.3, eps, eta)[0]
        print("froot grad check", (gp - gm) / (2 * h), np.sum(dA * E) + dn @ dv)
    # crystal alone with (F): Astra-type single stack
    for nn in ([0, 0, 1.], [1, 1, 0.], [1, 1, 1.]):
        print(nn, [v for v in froot(C, np.array(nn))[1][:1]], "m =", froot(C, np.array(nn))[1][0] / 2)
