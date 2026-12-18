"""A discretised periodic cell, used as a geometry other than a laminate.

Omega is the N x N grid of the unit torus (N odd) with the uniform measure, chi a pixel image, and
Pi_j the projection onto the discrete Fourier modes k (centred, |k_i| <= (N-1)/2) on the j-th line
through the origin. These projections are orthogonal and sum to phi - <phi>, which is all that the
lemmas of the paper use, so every statement made "in every geometry" applies here too. E is the set
of fields whose mode at k is parallel to k, i.e. the spectral gradients of periodic potentials.
Floating point (numpy, float64): results are compared with a stated tolerance.
"""
import numpy as np


class Torus:
    def __init__(self, chi, lattice=None):
        """chi on the N x N grid of the unit torus; with lattice = P (2 x 2) the cell is instead periodic on
        the lattice P Z^2 (the image of the unit torus under x -> Px), and its frequencies are
        nu = P^{-T} k, k in Z^2, the dual lattice."""
        chi = np.asarray(chi, dtype=float)
        N = chi.shape[0]
        assert N % 2 == 1 and chi.shape == (N, N)
        self.N, self.chi, self.f = N, chi, chi.mean()
        k = np.rint(np.fft.fftfreq(N, 1.0 / N)).astype(int)
        self.k1, self.k2 = np.meshgrid(k, k, indexing="ij")
        PiT = np.eye(2) if lattice is None else np.linalg.inv(np.asarray(lattice, float)).T
        self.nu1 = PiT[0, 0] * self.k1 + PiT[0, 1] * self.k2   # the frequency nu = P^{-T} k
        self.nu2 = PiT[1, 0] * self.k1 + PiT[1, 1] * self.k2
        r = np.hypot(self.nu1, self.nu2)
        r[0, 0] = 1.0
        self.n1, self.n2 = self.nu1 / r, self.nu2 / r      # the unit direction n of the mode
        g = np.gcd(np.abs(self.k1), np.abs(self.k2))
        g[0, 0] = 1
        p1, p2 = self.k1 // g, self.k2 // g
        flip = (p1 < 0) | ((p1 == 0) & (p2 < 0))
        p1, p2 = np.where(flip, -p1, p1), np.where(flip, -p2, p2)
        self.line = p1 * (4 * N) + p2                     # an id of the line of k
        self.line[0, 0] = -10**9
        self._G = None

    def T(self, a, phi):
        """T_a phi = sum_j a(n_j) Pi_j phi, a Fourier multiplier (a is a function of n1, n2)."""
        with np.errstate(invalid="ignore", divide="ignore"):     # the mode k = 0 is dropped below
            A = np.broadcast_to(a(self.n1, self.n2), self.n1.shape).copy()
        A[0, 0] = 0
        out = np.fft.ifft2(A * np.fft.fft2(phi))
        return out.real if (np.isrealobj(A) and np.isrealobj(phi)) else out

    def mu(self, a):
        return np.mean(self.chi * self.T(a, self.chi))

    def K(self, a, b):
        return np.mean(self.chi * self.T(a, self.chi) * self.T(b, self.chi))

    def proj_lines(self, lines, phi):
        """sum of Pi_j phi over the lines j in the set lines."""
        mask = np.isin(self.line, list(lines)).astype(float)
        return np.real(np.fft.ifft2(mask * np.fft.fft2(phi)))

    def grad_mats(self):
        """The real N^2 x N^2 matrices of the spectral derivatives d/dx1, d/dx2."""
        if self._G is None:
            N = self.N
            I = np.eye(N * N).reshape(N * N, N, N)
            F = np.fft.fft2(I, axes=(1, 2))
            G = []
            for kd in (self.nu1, self.nu2):
                R = np.real(np.fft.ifft2(2j * np.pi * kd[None] * F, axes=(1, 2)))
                G.append(R.reshape(N * N, N * N).T)
            self._G = G
        return self._G

    def effective(self, L0, L1):
        """L_* from the minimum (eq:min) over E^npot, by a dense solve of the normal equations."""
        L0, L1 = np.asarray(L0, float), np.asarray(L1, float)
        d = L0.shape[0]
        npot = d // 2
        N2 = self.N ** 2
        G1, G2 = self.grad_mats()
        c = self.chi.reshape(-1)
        Lx = L0[None] + c[:, None, None] * (L1 - L0)[None]          # N2 x d x d
        # field component (i, s) = G_s phi_i ; build the operator from potentials to fields
        Gs = (G1, G2)
        Q = np.zeros((npot * N2, npot * N2))
        for i in range(npot):
            for ip in range(npot):
                blk = np.zeros((N2, N2))
                for s in range(2):
                    for sp in range(2):
                        blk += Gs[s].T @ (Lx[:, 2 * i + s, 2 * ip + sp][:, None] * Gs[sp])
                Q[i * N2:(i + 1) * N2, ip * N2:(ip + 1) * N2] = blk / N2
        # the constants are the null space: add the projection onto them for each potential
        for i in range(npot):
            Q[i * N2:(i + 1) * N2, i * N2:(i + 1) * N2] += 1.0 / N2
        Lstar = np.zeros((d, d))
        for a in range(d):
            e = np.zeros(d)
            e[a] = 1.0
            Le = Lx @ e                                              # N2 x d
            rhs = np.zeros(npot * N2)
            for i in range(npot):
                for s in range(2):
                    rhs[i * N2:(i + 1) * N2] -= Gs[s].T @ Le[:, 2 * i + s] / N2
            phi = np.linalg.solve(Q, rhs)
            E = np.tile(e, (N2, 1))
            for i in range(npot):
                for s in range(2):
                    E[:, 2 * i + s] += Gs[s] @ phi[i * N2:(i + 1) * N2]
            Lstar[:, a] = np.einsum("xab,xb->a", Lx, E) / N2
        return Lstar

    def Ydef(self, s0, s1):
        """Y of (eq:Ydef) from its definition, by the KKT system of the constrained minimum."""
        N2 = self.N ** 2
        f = self.f
        g = 1 - f
        G1, G2 = self.grad_mats()
        c = self.chi.reshape(-1)
        Zr = np.array([c @ G1, c @ G2]) / N2 / (f * g)                 # zeta(G phi) = Zr phi
        W = [G1 - np.outer(c - f, Zr[0]), G2 - np.outer(c - f, Zr[1])]  # w° = W phi
        S = np.asarray(s0, float)[None] + c[:, None, None] * (np.asarray(s1, float) - np.asarray(s0, float))[None]
        Q = sum(W[a].T @ (S[:, a, b][:, None] * W[b]) for a in range(2) for b in range(2)) / N2
        Q += 1.0 / N2                                                 # pin the constants
        KKT = np.zeros((N2 + 2, N2 + 2))
        KKT[:N2, :N2] = Q
        KKT[:N2, N2:] = Zr.T
        KKT[N2:, :N2] = Zr
        rhs = np.zeros((N2 + 2, 2))
        rhs[N2:, :] = np.eye(2)
        C = np.linalg.solve(KKT, rhs)[:N2]
        Q -= 1.0 / N2
        return C.T @ Q @ C / (f * g)


def four_rectangles(N=25):
    """chi_sq on the N x N grid, N a multiple of 5: u = 1 where x1 < 2/5, w = 1 where x2 < 1/5."""
    x = np.arange(N) / N
    u = (x < 2 / 5).astype(float)[:, None] * np.ones((1, N))
    w = np.ones((N, 1)) * (x < 1 / 5).astype(float)[None, :]
    return u + w - 2 * u * w, u, w


def random_cell(rng, N=15, blocks=5):
    """A random pixel cell made of blocks x blocks squares, with both phases present."""
    while True:
        b = rng.integers(0, 2, size=(blocks, blocks))
        if 0 < b.mean() < 1:
            return np.kron(b, np.ones((N // blocks, N // blocks)))
