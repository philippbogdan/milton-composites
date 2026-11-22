"""Basic objects for 3D elasticity in the orthonormal Kelvin (Mandel) basis.

V = Sym(3) with basis order 11,22,33,23,31,12 (shear entries carry 1/sqrt2).
A rotation R acts on V by E -> R E R^T, a 6x6 orthogonal matrix rot6(R).
Multi-load fields are 6x6 matrices X (row = field component, column = load),
vectorised row-major, so that rotation of field and load indices together is
kron(rot6(R), rot6(R)).
"""
import numpy as np

S2 = np.sqrt(2.0)

def kelvin_basis():
    B = np.zeros((6, 3, 3))
    B[0, 0, 0] = 1; B[1, 1, 1] = 1; B[2, 2, 2] = 1
    B[3, 1, 2] = B[3, 2, 1] = 1 / S2
    B[4, 0, 2] = B[4, 2, 0] = 1 / S2
    B[5, 0, 1] = B[5, 1, 0] = 1 / S2
    return B

KB = kelvin_basis()

def to_vec(E):
    return np.einsum('kij,ij->k', KB, E)

def to_mat(v):
    return np.einsum('k,kij->ij', v, KB)

def rot6(R):
    M = np.zeros((6, 6))
    for j in range(6):
        M[:, j] = to_vec(R @ KB[j] @ R.T)
    return M

def gen3(k):
    """so(3) generator: rotation about axis k."""
    L = np.zeros((3, 3))
    i, j = (k + 1) % 3, (k + 2) % 3
    L[i, j] = -1; L[j, i] = 1
    return L

def gen6(k):
    """Derivative of rot6 along generator k: E -> L E - E L."""
    L = gen3(k)
    M = np.zeros((6, 6))
    for j in range(6):
        M[:, j] = to_vec(L @ KB[j] - KB[j] @ L)
    return M

e_h = np.array([1, 1, 1, 0, 0, 0]) / np.sqrt(3.0)   # unit hydrostatic
J6 = np.outer(e_h, e_h)
D6 = np.eye(6) - J6

def iso(a, b):
    """Isotropic stiffness with eigenvalues a=3k on J and b=2m on D."""
    return a * J6 + b * D6

def rot_axis(axis, ang):
    axis = np.asarray(axis, float); axis = axis / np.linalg.norm(axis)
    K = np.array([[0, -axis[2], axis[1]], [axis[2], 0, -axis[0]], [-axis[1], axis[0], 0]])
    return np.eye(3) + np.sin(ang) * K + (1 - np.cos(ang)) * K @ K

def rand_rot(rng):
    q = rng.normal(size=4); q /= np.linalg.norm(q)
    return quat_rot(q)

def quat_rot(q):
    w, x, y, z = q
    return np.array([
        [1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
        [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
        [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]])

def hill(C):
    """Voigt/Reuss eigenvalues: (aV, aR, bV, bR) with a=3k, b=2m."""
    S = np.linalg.inv(C)
    aV = e_h @ C @ e_h
    aR = 1.0 / (e_h @ S @ e_h)
    bV = np.trace(D6 @ C) / 5.0
    bR = 5.0 / np.trace(D6 @ S)
    return aV, aR, bV, bR

def wave_basis(n):
    """Orthonormal bases (as 6xk matrices) of strain waves U_n={n(.)v} and
    stress waves V_n={tau: tau n=0} for a unit vector n."""
    n = np.asarray(n, float); n = n / np.linalg.norm(n)
    U = np.zeros((6, 3))
    for k in range(3):
        v = np.zeros(3); v[k] = 1
        U[:, k] = to_vec(0.5 * (np.outer(n, v) + np.outer(v, n)))
    Q, _ = np.linalg.qr(U)
    # complement
    P = np.eye(6) - Q @ Q.T
    w, vec = np.linalg.eigh(P)
    Vn = vec[:, w > 0.5]
    return Q, Vn

def laminate(As, fs, n):
    """Effective stiffness of a simple laminate of stiffnesses As with volume
    fractions fs and layer normal n (exact, any number of layers)."""
    U, Vn = wave_basis(n)
    fs = np.asarray(fs, float); fs = fs / fs.sum()
    P1 = np.zeros((3, 3)); P2 = np.zeros((3, 3)); P3 = np.zeros((3, 3))
    for A, f in zip(As, fs):
        P = U.T @ A @ U; Q = U.T @ A @ Vn; R = Vn.T @ A @ Vn
        Pi = np.linalg.inv(P)
        P1 += f * Pi; P2 += f * Pi @ Q; P3 += f * (R - Q.T @ Pi @ Q)
    P = np.linalg.inv(P1); Q = P @ P2; R = P3 + Q.T @ P1 @ Q
    return U @ P @ U.T + U @ Q @ Vn.T + Vn @ Q.T @ U.T + Vn @ R @ Vn.T

def cubic(a, d, o):
    """Cubic stiffness with eigenvalues a (hydrostatic), d (diagonal traceless), o (off-diagonal)."""
    Pd = np.zeros((6, 6)); Pd[:3, :3] = np.eye(3) - np.ones((3, 3)) / 3
    Po = np.zeros((6, 6)); Po[3:, 3:] = np.eye(3)
    return a * J6 + d * Pd + o * Po
