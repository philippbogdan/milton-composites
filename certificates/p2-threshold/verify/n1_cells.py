"""Independent numerical check of the scalar (n=1) claims.

Random pairs A,B in Sym^+(2) (generic: noncommuting, not ordered), random periodic two-phase cells:
  * C_* by a Fourier (FFT, conjugate-gradient) cell solver,
  * Y recovered from C(Y) = V - f g D (S0+Y)^{-1} D,  D = B-A,
  * check  min(det A,det B) <= det Y <= max(det A,det B)   [claim (10)]  (up to discretisation error),
  * check planar duality of the solver:  C(sigma^d) = R C^{-1} R^T,
  * rebuild C_* as an explicit laminate of rank <= 3 at the same fraction f from the
    layer formula only (A-coated, B-coated, final layering) and report |C_lam - C_*|.
Also checks the same statements on exactly computed random hierarchical laminates.
"""
import sys
import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
R = np.array([[0., -1.], [1., 0.]])


def rand_spd():
    th = rng.uniform(0, np.pi); c, s = np.cos(th), np.sin(th)
    Q = np.array([[c, -s], [s, c]])
    return Q @ np.diag(10 ** rng.uniform(-1, 1, 2)) @ Q.T


def lam(C1, C2, w, n):
    """layers of C1 (proportion w) and C2 with unit normal n"""
    D = C1 - C2
    return w * C1 + (1 - w) * C2 - w * (1 - w) * np.outer(D @ n, D @ n) / (n @ ((1 - w) * C1 + w * C2) @ n)


def cell_tensor(chi, A, B, tol=1e-11):
    """effective tensor of sigma = A + chi (B-A) on the unit torus, pixel grid, Fourier Galerkin + CG"""
    N = chi.shape[0]
    k = np.fft.fftfreq(N, 1.0 / N)
    kx, ky = np.meshgrid(k, k, indexing='ij')
    if N % 2 == 0:  # drop Nyquist modes to keep the real symmetric structure
        nyq = (np.abs(kx) == N // 2) | (np.abs(ky) == N // 2)
    else:
        nyq = np.zeros_like(kx, bool)
    s11 = A[0, 0] + chi * (B[0, 0] - A[0, 0]); s12 = A[0, 1] + chi * (B[0, 1] - A[0, 1]); s22 = A[1, 1] + chi * (B[1, 1] - A[1, 1])
    a0 = 0.5 * (np.trace(A) + np.trace(B)) / 2
    k2 = kx**2 + ky**2; k2[0, 0] = 1.0

    def grad(ph):
        return np.fft.ifft2(1j * kx * ph).real, np.fft.ifft2(1j * ky * ph).real

    def op(ph):  # ph in Fourier space -> -div sigma grad
        e1, e2 = grad(ph)
        j1, j2 = s11 * e1 + s12 * e2, s12 * e1 + s22 * e2
        out = -(1j * kx * np.fft.fft2(j1) + 1j * ky * np.fft.fft2(j2))
        out[nyq] = 0; out[0, 0] = 0
        return out

    C = np.zeros((2, 2))
    for i in range(2):
        d = np.zeros(2); d[i] = 1
        j1, j2 = s11 * d[0] + s12 * d[1], s12 * d[0] + s22 * d[1]
        rhs = 1j * kx * np.fft.fft2(j1) + 1j * ky * np.fft.fft2(j2)
        rhs[nyq] = 0; rhs[0, 0] = 0
        x = np.zeros_like(rhs); r = rhs.copy(); z = r / (a0 * k2); p = z.copy()
        rz = np.vdot(r, z).real; r0 = np.sqrt(np.vdot(r, r).real) + 1e-300
        for _ in range(4000):
            Ap = op(p); al = rz / np.vdot(p, Ap).real
            x += al * p; r -= al * Ap
            if np.sqrt(np.vdot(r, r).real) < tol * r0:
                break
            z = r / (a0 * k2); rz2 = np.vdot(r, z).real; p = z + (rz2 / rz) * p; rz = rz2
        e1, e2 = grad(x); e1 += d[0]; e2 += d[1]
        C[:, i] = [(s11 * e1 + s12 * e2).mean(), (s12 * e1 + s22 * e2).mean()]
    return 0.5 * (C + C.T)


def Y_from_C(C, A, B, f):
    g = 1 - f; D = B - A; V = g * A + f * B; S0 = f * A + g * B
    return f * g * D @ np.linalg.inv(V - C) @ D - S0


def C_from_Y(Y, A, B, f):
    g = 1 - f; D = B - A; V = g * A + f * B; S0 = f * A + g * B
    return V - f * g * D @ np.linalg.inv(S0 + Y) @ D


def coated(core, coat, f_core, Y):
    """sequential laminate: start with `core`, add `coat` along normals from T=(coat+Y)^{-1}; final core fraction f_core"""
    w, v = np.linalg.eigh(np.linalg.cholesky(coat).T @ np.linalg.inv(coat + Y) @ np.linalg.cholesky(coat))
    # use symmetric square root instead of cholesky for the congruence
    ev, evec = np.linalg.eigh(coat); rt = evec @ np.diag(np.sqrt(ev)) @ evec.T; irt = np.linalg.inv(rt)
    w, v = np.linalg.eigh(rt @ np.linalg.inv(coat + Y) @ rt)
    assert abs(w.sum() - 1) < 1e-8 and w.min() > -1e-12, (w, w.sum())
    C = core.copy(); frac = 1.0
    for wi, vi in zip(w, v.T):
        if wi <= 0:
            continue
        n = irt @ vi; n /= np.linalg.norm(n)
        new = frac - (1 - f_core) * wi          # decrease of core fraction by g*omega_i
        C = lam(C, coat, new / frac, n); frac = new
    return C


def rebuild(Y, A, B, f):
    """explicit rank<=3 laminate with phase-B fraction f whose tensor should equal C(Y)"""
    a, b = sorted([np.linalg.det(A), np.linalg.det(B)])
    u = np.array([1.0, 0.0]); dY = np.linalg.det(Y); q = u @ np.linalg.solve(Y, u)
    ends = []
    for target in (np.linalg.det(A), np.linalg.det(B)):
        s = (target / dY - 1) / q
        ends.append(Y + s * np.outer(u, u))
    CA = coated(B, A, f, ends[0])          # A-coated: core B at fraction f
    CB = coated(A, B, 1 - f, ends[1])      # B-coated: core A at fraction g
    target = C_from_Y(Y, A, B, f)
    z = CA - CB
    ev, evec = np.linalg.eigh(z); i = np.argmax(np.abs(ev)); zdir = evec[:, i]
    n = R @ zdir
    # arithmetic mixture weight
    w = np.sum((target - CB) * z) / np.sum(z * z) if np.abs(ev).max() > 1e-13 else 1.0
    assert -1e-9 <= w <= 1 + 1e-9, w
    return lam(CA, CB, min(max(w, 0), 1), n)


def random_cell(N):
    kind = rng.integers(3)
    if kind == 0:   # thresholded smooth random field
        k = np.fft.fftfreq(N, 1.0 / N); kx, ky = np.meshgrid(k, k, indexing='ij')
        g = np.fft.ifft2(np.fft.fft2(rng.standard_normal((N, N))) * np.exp(-(kx**2 + ky**2) / rng.uniform(4, 40))).real
        return (g > np.quantile(g, rng.uniform(0.2, 0.8))).astype(float)
    x = (np.arange(N) + 0.5) / N; X, Yg = np.meshgrid(x, x, indexing='ij')
    if kind == 1:   # ellipse inclusion
        a, b, th = rng.uniform(0.15, 0.45), rng.uniform(0.1, 0.3), rng.uniform(0, np.pi)
        xr = (X - .5) * np.cos(th) + (Yg - .5) * np.sin(th); yr = -(X - .5) * np.sin(th) + (Yg - .5) * np.cos(th)
        return ((xr / a)**2 + (yr / b)**2 < 1).astype(float)
    p1, p2 = rng.uniform(0.15, 0.85, 2)   # four-rectangle checkerboard
    uu = (X < p1).astype(float); ww = (Yg < p2).astype(float)
    return uu + ww - 2 * uu * ww


print("== exact random hierarchical laminates ==")
worst = 0.0; cnt = 0; worst_rb = 0.0
for it in range(3000):
    A, B = rand_spd(), rand_spd()
    def tree(d):
        if d == 0 or rng.random() < 0.2:
            ph = rng.integers(2); return (B if ph else A), float(ph)
        (C1, f1), (C2, f2) = tree(d - 1), tree(d - 1)
        w = rng.uniform(0.05, 0.95); th = rng.uniform(0, np.pi)
        return lam(C1, C2, w, np.array([np.cos(th), np.sin(th)])), w * f1 + (1 - w) * f2
    C, f = tree(5)
    if not 0.02 < f < 0.98:
        continue
    V = (1 - f) * A + f * B
    if np.linalg.cond(V - C) > 1e8:      # simple-laminate type degeneracy: Y infinite
        continue
    Y = Y_from_C(C, A, B, f)
    a, b = sorted([np.linalg.det(A), np.linalg.det(B)]); dY = np.linalg.det(Y)
    viol = max(a - dY, dY - b, 0) / b
    worst = max(worst, viol); cnt += 1
    if np.linalg.eigvalsh(Y).min() > 1e-6 and a * (1 + 1e-9) < dY < b * (1 - 1e-9) and np.linalg.cond(Y) < 1e6:
        worst_rb = max(worst_rb, np.abs(rebuild(Y, A, B, f) - C).max() / np.abs(C).max())
print(f"laminates tested {cnt}: max relative violation of det bound = {worst:.2e}; max rank-3 rebuild error = {worst_rb:.2e}")

print("== periodic cells (FFT) ==")
for N in (64, 128):
    worst = 0.0; worst_rb = 0.0; worst_dual = 0.0; margin = []
    for it in range(12):
        A, B = rand_spd(), rand_spd()
        chi = random_cell(N); f = chi.mean()
        C = cell_tensor(chi, A, B)
        Cd = cell_tensor(chi, R @ np.linalg.inv(A) @ R.T, R @ np.linalg.inv(B) @ R.T)
        worst_dual = max(worst_dual, np.abs(Cd - R @ np.linalg.inv(C) @ R.T).max() / np.abs(Cd).max())
        Y = Y_from_C(C, A, B, f)
        a, b = sorted([np.linalg.det(A), np.linalg.det(B)]); dY = np.linalg.det(Y)
        t = (np.log(dY) - np.log(a)) / (np.log(b) - np.log(a))
        margin.append(t)
        worst = max(worst, max(a - dY, dY - b, 0) / dY)
        if 1e-6 < t < 1 - 1e-6:
            worst_rb = max(worst_rb, np.abs(rebuild(Y, A, B, f) - C).max() / np.abs(C).max())
    print(f"N={N}: position of log det Y in [log a, log b] ranges over [{min(margin):.3f},{max(margin):.3f}] (claim: within [0,1]);"
          f" rel. violation {worst:.2e}; duality defect of solver {worst_dual:.2e}; rank-3 rebuild error {worst_rb:.2e}")
