"""Joint (strain,stress) second-moment exclusion test, normalised form.

v(a,b) = max { T(z) : T in K, nrm(T)=1 },  K = {T invariant: T<=0 on graph, T>=0 on waves}.
v>0  <=>  (a,b) is excluded by a quadratic certificate.
"""
import numpy as np, time
from translation import JB, joint_setup, zvec, joint_start
from sdp import LMI, solve

class Joint:
    def __init__(self, C):
        self.C = C
        G, W, FG, FW = joint_setup(C)
        self.G, self.W, self.FG, self.FW = G, W, FG, FW
        p = len(JB)
        A = np.hstack([FG.reshape(p, -1), FW.reshape(p, -1)])     # p x 2592
        u, s, vt = np.linalg.svd(A, full_matrices=True)
        r = int(np.sum(s > 1e-9 * s[0]))
        self.lin = u[:, r:]                 # lineality directions (columns), in y-space
        self.Bc = u[:, :r]                  # complement
        self.nrm = np.einsum('paa->p', FG) + np.einsum('paa->p', FW)
        y0 = joint_start(C)
        y0 = self.Bc @ (self.Bc.T @ y0)
        self.y0 = y0 / (self.nrm @ y0)
        # basis of {nrm.y=0} within complement
        nb = self.Bc.T @ self.nrm
        q, _ = np.linalg.qr(np.hstack([nb[:, None], np.eye(r)]))
        self.N = self.Bc @ q[:, 1:r]        # p x (r-1)
        self.blocksN = [np.tensordot(self.N.T, FG, axes=1), np.tensordot(self.N.T, FW, axes=1)]
        self.F0 = [np.tensordot(self.y0, FG, axes=1), np.tensordot(self.y0, FW, axes=1)]

    def cvec(self, a, b, lam=(1.0, 1.0)):
        z = zvec(a, b, lam)
        return np.array([z @ T @ z for T in JB])

    def value(self, a, b, lam=(1.0, 1.0), tmax=1e8, mu=10.0, verbose=False):
        c = self.cvec(a, b, lam)
        eq = np.abs(self.lin.T @ c).max() if self.lin.shape[1] else 0.0
        cz = self.N.T @ c
        blocks = [LMI(self.F0[0], self.blocksN[0]), LMI(self.F0[1], self.blocksN[1])]
        z, val, gap = solve(cz, blocks, np.zeros(self.N.shape[1]), tmax=tmax, mu=mu, verbose=verbose)
        y = self.y0 + self.N @ z
        return c @ y, y, eq

if __name__ == "__main__":
    from elas import cubic
    import sys
    C = cubic(1, 1, 0.5)
    Jt = Joint(C)
    print("dim invariant forms:", len(JB), " lineality dim:", Jt.lin.shape[1])
    for m in [0.3150, 0.3200, 0.3205, 0.32052, 0.32054, 0.3206, 0.3208, 0.3210, 0.3220, 0.33, 0.3499, 0.3501, 0.36]:
        t = time.time()
        val, y, eq = Jt.value(1.0, 2 * m)
        print(f"m={m:.5f}  v = {val:+.6e}   eq-viol={eq:.1e}  ({time.time()-t:.1f}s)")
        sys.stdout.flush()
