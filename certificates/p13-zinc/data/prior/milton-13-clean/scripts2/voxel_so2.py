"""Second-order marker energy of VOXEL textures (single scale, not laminates), cubic crystals.

A texture is one rotation per voxel of an N^3 periodic grid.  The piecewise-constant marker field has
Fourier coefficients  Khat(k+Nq) = d_k * prod_i sinc(pi (k_i+N q_i)/N) * phase,  d = DFT of the voxel
values, so   x W_B = sum_k Tr( d_k^H Gt(k) d_k ),   Gt(k) = sum_q prod_i sinc^2(.) * [x Gamma(n_{k+Nq})].
Truncating the alias sum gives a LOWER bound on W (all terms are nonnegative), hence a lower bound
   gamma(r) >= x W / |K|^2
from a genuine microstructure.  The texture is optimised by L-BFGS with FFT-based exact gradients."""
import sys
sys.path.insert(0, '../scripts')
import numpy as np
from elas import J6, D6, wave_basis
from lamtree import leaves_forward, leaves_backward, lbfgs
from so2 import K0

def gamma_x(nvec, r):
    """x*Gamma_{aJ+xD}(n) for arrays of directions nvec (...,3): 6x6 matrices, with a/x = 1/r - 2."""
    a = 1.0 / r - 2.0
    B = a * J6 + D6
    out = np.zeros(nvec.shape[:-1] + (6, 6))
    flat = nvec.reshape(-1, 3); o = out.reshape(-1, 6, 6)
    for i, n in enumerate(flat):
        U, _ = wave_basis(n)
        o[i] = U @ np.linalg.inv(U.T @ B @ U) @ U.T
    return out

def alias_symbol(N, r, Q=6):
    """Gt(k) for all grid frequencies, alias sum over |q_i| <= Q (lower bound)."""
    ks = np.fft.fftfreq(N, 1.0 / N).astype(int)
    Gt = np.zeros((N, N, N, 6, 6))
    qs = np.arange(-Q, Q + 1)
    # unique directions cache via direct loop over aliases (vectorised over the grid)
    K1, K2, K3 = np.meshgrid(ks, ks, ks, indexing='ij')
    def sinc2(k, q):
        x = (k + N * q) / N
        return np.sinc(x) ** 2            # np.sinc(x) = sin(pi x)/(pi x)
    from elas import KB
    a = 1.0 / r - 2.0
    for q1 in qs:
        s1 = sinc2(K1, q1)
        for q2 in qs:
            s2 = sinc2(K2, q2)
            for q3 in qs:
                s3 = sinc2(K3, q3)
                w = s1 * s2 * s3
                xi = np.stack([K1 + N * q1, K2 + N * q2, K3 + N * q3], -1).astype(float)
                nrm = np.linalg.norm(xi, axis=-1)
                ok = nrm > 0
                n = np.where(ok[..., None], xi / np.where(ok, nrm, 1)[..., None], 0.0)
                # x*Gamma(n) tau = 2 sym(n (x) P tau n) ... use closed form on Kelvin vectors:
                # <tau, xGamma tau> = 2|tau n|^2 + (3r-2)(n.tau n)^2  => xGamma = 2 A_n + (3r-2) v v^T
                # A_n: quadratic form tau -> |tau n|^2, v = Kelvin vector of n n^T
                v = np.einsum('Iij,...i,...j->...I', KB, n, n)
                An = np.einsum('Iij,...j,Jik,...k->...IJ', KB, n, KB, n)
                Gt += (w * ok)[..., None, None] * (2 * An + (3 * r - 2) * v[..., :, None] * v[..., None, :])
    return Gt

class Voxel:
    def __init__(self, N, r, Q=6):
        self.N = N; self.r = r
        self.Gt = alias_symbol(N, r, Q)
        self.nk2 = np.sum(K0 * K0)
    def fg(self, x, want_grad=True):
        N = self.N
        q = x.reshape(N ** 3, 4)
        K, cache = leaves_forward(q, K0)                    # (N^3,6,6)
        F = np.fft.fftn(K.reshape(N, N, N, 6, 6), axes=(0, 1, 2)) / N ** 3
        GF = np.einsum('...IJ,...JK->...IK', self.Gt, F)
        W = np.real(np.sum(np.conj(F) * GF))
        if not want_grad:
            return W / self.nk2
        # dW/dK(x) = 2 Re IFFT-type: W = sum_k F^H Gt F, F = (1/N^3) sum_x K(x) e^{-ikx}
        dK = 2 * np.real(np.fft.ifftn(GF, axes=(0, 1, 2)))   # includes the 1/N^3 of ifftn
        dK = dK.reshape(N ** 3, 6, 6); dK = 0.5 * (dK + np.transpose(dK, (0, 2, 1)))
        dq = leaves_backward(q, K0, cache, dK)
        return W / self.nk2, dq.ravel() / self.nk2

if __name__ == "__main__":
    N = 4; r = 7 / 24
    V = Voxel(N, r, Q=3)
    rng = np.random.default_rng(0); x = rng.normal(size=4 * N ** 3)
    W, g = V.fg(x); v = rng.normal(size=x.size); h = 1e-6
    print("grad check:", (V.fg(x + h * v, False) - V.fg(x - h * v, False)) / (2 * h), g @ v)
    # consistency: a two-layer laminate along z (voxel exact since it is piecewise constant on the grid)
    from so2 import Krot, q as qform
    q1 = rng.normal(size=4); q2 = rng.normal(size=4)
    x = np.zeros((N, N, N, 4)); x[:, :, :N // 2] = q1; x[:, :, N // 2:] = q2
    Wl = Voxel(N, r, Q=40).fg(x.ravel(), False)
    print("two-layer voxel W/|K|^2:", Wl, "  laminate formula:", 0.25 * qform(np.array([0, 0, 1.]), Krot(q1) - Krot(q2), r) / np.sum(K0 * K0))
