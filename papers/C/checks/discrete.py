"""Discrete periodic cells on an N^d grid (N odd), with fields described by their Fourier coefficients.

A mean-zero field of type L (L = J: compatible strains, L = N: equilibrated stresses) is a real grid field
whose discrete Fourier coefficient at every k != 0 lies in L_{k/|k|} (x) C. For odd N every such field is real
when its coefficients are, so these spaces are exact finite-dimensional analogues of the continuum ones, and the
algebra of Sections 2, 3 and 8 (Parseval, projections frequency by frequency) holds in them exactly.
The responses below are computed by direct minimisation over these spaces, not from any printed formula.
"""
import itertools

import numpy as np

from common import J_cols, N_cols, m_of, orth, proj, sqrtm_psd


def kvecs(N, d):
    f = np.fft.fftfreq(N) * N
    return np.array(list(itertools.product(f, repeat=d)))  # order matches np.fft over axes


def points(N, d):
    return np.array(list(itertools.product(range(N), repeat=d)))


def symbol(N, d, Dm, Ltype):
    """For each k (in fft order): the projection onto Dm^{1/2} L_{k/|k|}, zero at k = 0."""
    Dh = sqrtm_psd(Dm)
    m = m_of(d)
    ks = kvecs(N, d)
    out = np.zeros((len(ks), m, m))
    for idx, k in enumerate(ks):
        if not np.any(k):
            continue
        n = k / np.linalg.norm(k)
        Lc = J_cols(n) if Ltype == "J" else N_cols(n)
        out[idx] = proj(Dh @ Lc)
    return out


def field_projector(N, d, Dm, Ltype):
    """Dense real-space matrix (index = point*m + a) of the projection onto mean-zero Dm^{1/2}L fields."""
    m = m_of(d)
    S = symbol(N, d, Dm, Ltype).reshape((N,) * d + (m, m))
    K = np.real(np.fft.ifftn(S, axes=tuple(range(d))))
    P = points(N, d)
    diff = (P[:, None, :] - P[None, :, :]) % N
    Kxy = K[tuple(diff[..., i] for i in range(d))]  # (np, np, m, m)
    npts = len(P)
    return Kxy.transpose(0, 2, 1, 3).reshape(npts * m, npts * m)


def range_basis(Pm):
    w, U = np.linalg.eigh((Pm + Pm.T) / 2)
    return U[:, w > 0.5]


def const_fields(npts, m):
    return np.kron(np.ones((npts, 1)), np.eye(m))


def response_Z(chi, Bf, m):
    """T_Z with Z:T_Z Z = min over g in span(Bf) of <chi |Z + g|^2>; also the optimal fields."""
    npts = len(chi)
    w = np.repeat(np.sqrt(chi), m)
    Zr = const_fields(npts, m)
    c, *_ = np.linalg.lstsq(w[:, None] * Bf, -(w[:, None] * Zr), rcond=None)
    Zf = Zr + Bf @ c
    T = (Zf * np.repeat(chi, m)[:, None]).T @ Zf / npts
    return (T + T.T) / 2, Zf


def moment_Pi(chi, N, d, Dm, Ltype):
    """Pi = sum_k |eta^(k)|^2 Pi_{k/|k|} / (f(1-f)) for eta = 1 - chi, with Pi_n = Id - symbol."""
    eta = (1 - chi).reshape((N,) * d)
    eh = np.fft.fftn(eta) / eta.size
    wts = np.abs(eh.reshape(-1)) ** 2
    wts[0] = 0.0
    S = symbol(N, d, Dm, Ltype)
    m = m_of(d)
    f = chi.mean()
    Pi = np.einsum("k,kab->ab", wts, np.eye(m)[None] - S) / (f * (1 - f))
    return Pi, wts.sum(), f
