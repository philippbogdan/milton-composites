"""Independent check of the periodic side of the n=2 example.

Solves the full two-potential cell problem for the four-rectangle checkerboard (cuts 2/5, 1/5) with
L0=diag(1,M,M,1), L1=L0+t U S U^T by a general Fourier-collocation solver (no use of the reduced
equation), then compares H=U^T(C-L0)U with
     t f S - t^2 diag(mu(r),mu(p)) + t^3 K(p,r) S,      remainder <= t^4/(1-t)        [eq. (6)]
with mu, K evaluated from the Fourier coefficients of chi on the same grid.  Also prints
Psi = 9+27f+175mu(p)+5175mu(r)+7500K(p,r) for the checkerboard as M grows (claim: -> 0, |Psi|<=5350/sqrt(M)+7500/M^(1/4)).
"""
import numpy as np

N = 400
x = (np.arange(N) + 0.5) / N
X, Yg = np.meshgrid(x, x, indexing='ij')
u = (X < 0.4).astype(float); w = (Yg < 0.2).astype(float)
chi = u + w - 2 * u * w
f = chi.mean(); assert abs(f - 11 / 25) < 1e-12
k = np.fft.fftfreq(N, 1.0 / N); kx, ky = np.meshgrid(k, k, indexing='ij')
nz = (kx != 0) | (ky != 0)
S = np.array([[0., 1.], [1., 0.]])


def symbols(M):
    with np.errstate(invalid='ignore', divide='ignore'):
        p = np.where(nz, kx**2 / (kx**2 + M * ky**2), 0.0)
        r = np.where(nz, ky**2 / (M * kx**2 + ky**2), 0.0)
    return p, r


def moments(M):
    p, r = symbols(M)
    ch = np.fft.fft2(chi)
    Tp = np.fft.ifft2(p * ch).real; Tr = np.fft.ifft2(r * ch).real
    return (chi * Tp).mean(), (chi * Tr).mean(), (chi * Tp * Tr).mean()


def solve_full(M, t):
    """full 4-component problem: unknown periodic potentials phi_1, phi_2; fixed-point with reference medium L0"""
    L0 = np.array([1., M, M, 1.])
    C = np.zeros((4, 4))
    den1 = np.where(nz, kx**2 + M * ky**2, 1.0); den2 = np.where(nz, M * kx**2 + ky**2, 1.0)
    for i in range(4):
        E0 = np.zeros(4); E0[i] = 1
        E = [np.full((N, N), E0[c]) for c in range(4)]
        for it in range(500):
            # polarization tau = (L - L0) E = t*chi*(E[3] at slot 0, E[0] at slot 3)
            tau0 = t * chi * E[3]; tau3 = t * chi * E[0]
            # potential k solves  div(A_k grad phi_k) = -div(tau_k)
            ph1 = np.where(nz, -(1j * kx * np.fft.fft2(tau0)) / (-den1), 0)   # tau for potential 1 is along x
            ph2 = np.where(nz, -(1j * ky * np.fft.fft2(tau3)) / (-den2), 0)   # tau for potential 2 is along y
            new = [E0[0] + np.fft.ifft2(1j * kx * ph1).real, E0[1] + np.fft.ifft2(1j * ky * ph1).real,
                   E0[2] + np.fft.ifft2(1j * kx * ph2).real, E0[3] + np.fft.ifft2(1j * ky * ph2).real]
            err = max(np.abs(new[c] - E[c]).max() for c in range(4)); E = new
            if err < 1e-14:
                break
        J = [L0[0] * E[0] + t * chi * E[3], L0[1] * E[1], L0[2] * E[2], L0[3] * E[3] + t * chi * E[0]]
        C[:, i] = [j.mean() for j in J]
    return C


print(f"grid {N}x{N}, f = {f}")
for M, t in [(1.0, 0.3), (30.0, 0.5), (1e3, 0.2), (1e5, 0.05)]:
    C = solve_full(M, t)
    H = np.array([[C[0, 0] - 1, C[0, 3]], [C[3, 0], C[3, 3] - 1]])
    mup, mur, K = moments(M)
    E = H - (t * f * S - t**2 * np.diag([mur, mup]) + t**3 * K * S)
    other = np.abs(C - np.diag([1., M, M, 1.]) - np.array([[H[0, 0], 0, 0, H[0, 1]], [0, 0, 0, 0], [0, 0, 0, 0], [H[1, 0], 0, 0, H[1, 1]]])).max()
    print(f"M={M:g} t={t}: ||E||/(t^4/(1-t)) = {np.linalg.norm(E, 2) / (t**4 / (1 - t)):.4f} (claim <= 1);"
          f" entries of C-L0 outside the active block: {other:.1e}")
print("checkerboard statistic Psi(M) (exact axis part, grid-truncated off-axis part):")
for M in [1e2, 1e4, 1e6, 1e8, 1e10]:
    mup, mur, K = moments(M)
    psi = 9 + 27 * f + 175 * mup + 5175 * mur + 7500 * K
    print(f"  M={M:8.0e}  Psi = {psi: .3e}   proved bound {5350 / M**0.5 + 7500 / M**0.25:.3e}")
