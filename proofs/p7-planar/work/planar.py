"""Hole-free planar solids with the doubly coated disk law.

A solid D (phase 1) in a matrix (phase 2), one per cell of the unit square lattice or alone in the plane, has the
scalar law  (z-q)/(z+q) = f t/(1 - r t^2),  t = (eps1-q)/(eps1+q),  exactly when, on its boundary,
        g = P(M),      W = P(M conj g) = r   (a real constant),
where M = d(conj gamma)/d(gamma) along the boundary curve gamma and P is the interior trace of the Cauchy integral
(1/2 pi i) oint k(y-z) p(y) dy with k = Weierstrass zeta of the lattice (k(u) = 1/u in free space).
Then r = <|g|^2>_D.

The boundary is parametrised by the Laurent polynomial of an exterior conformal map with m-fold and mirror symmetry,
        gamma(theta) = c e^{i theta} (1 + sum_{j>=1} beta_j e^{-i m j theta}),   beta_j real.
"""
import numpy as np

Q2 = np.exp(-2 * np.pi)
NSER = 14
_QCO = np.array([Q2 ** n / (1 - Q2 ** n) for n in range(1, NSER + 1)])


def zeta_square_series(u):
    """Weierstrass zeta of the unit square lattice by its theta-type series (reference implementation)."""
    k = np.round(u.imag)
    v = u - 1j * k
    s = np.zeros_like(v)
    for n in range(1, NSER + 1):
        s += _QCO[n - 1] * np.sin(2 * np.pi * n * v)
    return np.pi * v + np.pi * np.cos(np.pi * v) / np.sin(np.pi * v) + 4 * np.pi * s - 1j * np.pi * k


def _eisenstein_square(kmax=27):
    """lattice sums G_{4k} = sum' omega^{-4k} of the unit square lattice, from the q-expansion at tau = i"""
    from math import factorial, pi, exp
    q = exp(-2 * pi)
    out = []
    for k in range(1, kmax + 1):
        w = 4 * k
        M_ = 400
        zeta_w = sum(n ** -float(w) for n in range(1, M_)) + M_ ** (1.0 - w) / (w - 1) + 0.5 * M_ ** -float(w) + w * M_ ** (-1.0 - w) / 12
        sig = sum(sum(d ** (w - 1) for d in range(1, n + 1) if n % d == 0) * q ** n for n in range(1, 12))
        out.append(2 * zeta_w + 2 * (2 * pi) ** w / factorial(w - 1) * sig)       # (2 pi i)^{4k} = (2 pi)^{4k}
    return np.array(out)


_G4K = _eisenstein_square()


def zeta_square(u):
    """Weierstrass zeta of the unit square lattice: reduce u to the central cell, then
    zeta(v) = 1/v - sum_k G_{4k} v^{4k-1};  zeta(v + n + i l) = zeta(v) + pi (n - i l)."""
    n = np.round(u.real); l = np.round(u.imag)
    v = u - n - 1j * l
    w = (v * v) ** 2
    acc = np.full_like(v, _G4K[-1])
    for g in _G4K[-2::-1]:
        acc = acc * w + g
    return 1.0 / v + np.pi * (n - 1j * l) - acc * v ** 3


# ---- triangular (hexagonal) lattice of unit cell area: periods A_HEX and A_HEX e^{i pi/3}
A_HEX = (2.0 / np.sqrt(3.0)) ** 0.5


def _eisenstein_hex(kmax=20):
    """lattice sums G_{6k} = sum' omega^{-6k} of the unit-area triangular lattice, from the q-expansion at tau = e^{i pi/3}"""
    from math import factorial, pi, exp, sqrt
    q = -exp(-pi * sqrt(3.0))                       # e^{2 pi i tau}
    out = []
    for k in range(1, kmax + 1):
        w = 6 * k
        M_ = 400
        zeta_w = sum(n ** -float(w) for n in range(1, M_)) + M_ ** (1.0 - w) / (w - 1) + 0.5 * M_ ** -float(w)
        sig = sum(sum(d ** (w - 1) for d in range(1, n + 1) if n % d == 0) * q ** n for n in range(1, 14))
        g = 2 * zeta_w + 2 * (-1) ** (w // 2) * (2 * pi) ** w / factorial(w - 1) * sig     # (2 pi i)^w = (-1)^{w/2} (2 pi)^w
        out.append(g / A_HEX ** w)
    return np.array(out)


_G6K = _eisenstein_hex()
_TAU_HEX = np.exp(1j * np.pi / 3)


def zeta_hex(u):
    """Weierstrass zeta of the unit-area triangular lattice: reduce u to the nearest lattice point lam, then
    zeta(v) = 1/v - sum_k G_{6k} v^{6k-1};  zeta(v + lam) = zeta(v) + pi conj(lam)."""
    y = u.imag / (A_HEX * _TAU_HEX.imag)
    x = u.real / A_HEX - y * _TAU_HEX.real
    x0 = np.floor(x); y0 = np.floor(y)
    best = None; lam = None
    for dx in (0.0, 1.0):
        for dy in (0.0, 1.0):
            cand = A_HEX * ((x0 + dx) + (y0 + dy) * _TAU_HEX)
            dist = np.abs(u - cand)
            if best is None:
                best, lam = dist, cand
            else:
                sel = dist < best
                best = np.where(sel, dist, best); lam = np.where(sel, cand, lam)
    v = u - lam
    w = (v * v * v) ** 2
    acc = np.full_like(v, _G6K[-1])
    for g in _G6K[-2::-1]:
        acc = acc * w + g
    return 1.0 / v + np.pi * np.conj(lam) - acc * v ** 5


LATTICE_KIND = "square"


def set_lattice_kind(name):
    global LATTICE_KIND
    LATTICE_KIND = name


_RHO30 = np.exp(1j * np.pi / 6)


def zeta_hex30(u):
    """the triangular lattice turned by 30 degrees (periods A_HEX e^{i pi/6} and i A_HEX): the directions 0, 120, 240
    degrees then point at centroids of lattice triangles instead of at nearest neighbours"""
    return np.conj(_RHO30) * zeta_hex(np.conj(_RHO30) * u)


def zeta_lattice(u):
    if LATTICE_KIND == "hex":
        return zeta_hex(u)
    if LATTICE_KIND == "hex30":
        return zeta_hex30(u)
    return zeta_square(u)


def _rep(a):
    """representation parameter: a float a (square-root cut) or a pair (a, p) with root exponent p"""
    return a if isinstance(a, tuple) else (float(a), 0.5)


def tau_fn(t, a):
    """the variable tau(t) used to expand the boundary map, and q = t tau'(t)/tau(t).
    tau = ((sigma-1)/(sigma+1)) / normalisation, sigma = (1 + a t)^|p|.  It opens a branch point of exponent |p|
    at t = -1/a (|p| = 1/2: a square-root cut; |p| = 1/(m-1) is the exponent found for the m-fold families).
    |tau| <= 1 on the circle |t| = 1.  For a = 0, tau = t.
    The sign of p selects the basis in which the boundary is expanded (see basis): p > 0 the powers of tau,
    p < 0 polynomials in tau that are orthonormal on the circle."""
    a, p = _rep(a)
    p = abs(p)
    if a == 0.0:
        return t, np.ones_like(t)
    sig = (1 + a * t) ** p
    smin = (1 - abs(a)) ** p
    norm = (1 - smin) / (1 + smin)
    tau = (sig - 1) / (sig + 1) / norm
    q = 2 * p * a * t * sig / ((1 + a * t) * (sig * sig - 1))
    return tau, q


_ARNOLDI = {}


def _arnoldi(a, p, K):
    """recurrence coefficients of the polynomials Q_1..Q_K in tau (no constant term, real coefficients) that are
    orthonormal for the real inner product on the circle |t| = 1:  nrm[j+1] Q_{j+1} = tau Q_j - sum_i H[i,j] Q_i."""
    key = (float(a), float(p), int(K))
    if key not in _ARNOLDI:
        n = int(min(max(64 * max(K, 8), 12.0 / max(1 - abs(a), 1e-6)), 400000))
        t = np.exp(-2j * np.pi * np.arange(n) / n)
        tau = tau_fn(t, (a, p))[0]
        Q = np.empty((n, K), complex); H = np.zeros((K, K)); nrm = np.zeros(K)
        nrm[0] = np.sqrt((np.abs(tau) ** 2).sum() / n); Q[:, 0] = tau / nrm[0]
        for j in range(K - 1):
            v = tau * Q[:, j]
            for _ in range(2):                                  # Gram-Schmidt, twice
                h = (Q[:, :j + 1].real.T @ v.real + Q[:, :j + 1].imag.T @ v.imag) / n
                v = v - Q[:, :j + 1] @ h
                H[:j + 1, j] += h
            nrm[j + 1] = np.sqrt((np.abs(v) ** 2).sum() / n); Q[:, j + 1] = v / nrm[j + 1]
        if len(_ARNOLDI) > 200:
            _ARNOLDI.clear()
        _ARNOLDI[key] = (H, nrm)
    return _ARNOLDI[key]


_BASIS = {}


def basis(t, K, m, a):
    """functions E_k and F_k on the nodes t = e^{-i m theta} with
        gamma = c e^{i theta} (1 + sum_k beta_k E_k),   d gamma/d theta = i c e^{i theta} (1 + sum_k beta_k F_k).
    p > 0 (or a = 0): E_k = tau^k.  p < 0: E_k = Q_k(tau), the orthonormal polynomials of _arnoldi, evaluated by their
    recurrence, which stays accurate where the powers of tau are nearly dependent."""
    a_, p_ = _rep(a)
    key = (float(a_), float(p_), int(K), int(m), len(t))
    if key in _BASIS:
        return _BASIS[key]
    tau, q = tau_fn(t, (a_, p_))
    if p_ > 0 or a_ == 0.0:
        j = np.arange(1, K + 1)
        E = tau[:, None] ** j[None, :]
        out = (E, E * (1 - m * j[None, :] * q[:, None]))
    else:
        H, nrm = _arnoldi(a_, abs(p_), K)
        Q = np.empty((len(t), K), complex); D = np.empty((len(t), K), complex)       # D_k = tau dQ_k/dtau
        Q[:, 0] = tau / nrm[0]; D[:, 0] = Q[:, 0]
        for j in range(K - 1):
            tq = tau * Q[:, j]
            Q[:, j + 1] = (tq - Q[:, :j + 1] @ H[:j + 1, j]) / nrm[j + 1]
            D[:, j + 1] = (tq + tau * D[:, j] - D[:, :j + 1] @ H[:j + 1, j]) / nrm[j + 1]
        out = (Q, Q - m * q[:, None] * D)
    if len(_BASIS) >= 3:
        _BASIS.pop(next(iter(_BASIS)))
    _BASIS[key] = out
    return out


def curve(c, beta, m, N, a=0.0):
    """gamma = c zeta u(t), t = zeta^{-m}, u = 1 + sum_k beta_k E_k(t)  (see basis and tau_fn)."""
    th = 2 * np.pi * np.arange(N) / N
    w = np.exp(1j * th)
    t = np.exp(-1j * m * th)
    E, Eq = basis(t, len(beta), m, a)
    gam = c * w * (1 + E @ beta)
    dgam = 1j * c * w * (1 + Eq @ beta)
    return th, gam, dgam


def area(c, beta, m, a=0.0, N=None):
    if _rep(a)[0] == 0.0:
        j = np.arange(1, len(beta) + 1)
        return np.pi * c * c * (1 - ((m * j - 1) * beta ** 2).sum())
    N = N or 16 * m * max(8, len(beta))
    th, gam, dgam = curve(c, beta, m, N, a)
    return 0.5 * (np.conj(gam) * dgam).imag.sum() * 2 * np.pi / N


def convert(beta, m, a_old, a_new, K_new, N=None):
    """coefficients in the basis of a_new of the curve given in the basis of a_old (least squares on the circle)"""
    sharp = min(1 - abs(_rep(a_old)[0]) if _rep(a_old)[0] != 0 else 1.0, 1 - abs(_rep(a_new)[0]) if _rep(a_new)[0] != 0 else 1.0)
    n1 = N // m if N else int(min(max(16 * max(8, len(beta), K_new), 8.0 / max(sharp, 1e-5)), 200000))
    t = np.exp(-2j * np.pi * np.arange(n1) / n1)        # one period of t suffices
    u1 = basis(t, len(beta), 1, a_old)[0] @ np.asarray(beta, float)
    E = basis(t, K_new, 1, a_new)[0]
    A = np.concatenate([E.real, E.imag]); y = np.concatenate([u1.real, u1.imag])
    co = np.linalg.lstsq(A, y, rcond=None)[0]
    return co, np.abs(E @ co - u1).max()


def tau_max(a):
    """kept for older scripts: normalisation of the square-root cut variable 4t/(1+sqrt(1+a t))^2"""
    a = _rep(a)[0]
    if a == 0.0:
        return 1.0
    return 4.0 / (1 + np.sqrt(1 - abs(a))) ** 2


def ddtheta(p):
    N = len(p)
    k = np.fft.fftfreq(N, 1.0 / N)
    return np.fft.ifft(1j * k * np.fft.fft(p))


def kernel_matrix(gam, dgam, rows, lattice):
    """matrix A with (P p)(z_i) = p_i + sum_j A_ij (p_j - p_i) + D_i p'(theta_i), for target rows.
    Built in blocks of rows so that the temporaries of the lattice kernel stay below about 100 MB."""
    N = len(gam)
    rows = np.asarray(rows)
    A = np.empty((len(rows), N), dtype=complex)
    block = max(1, 400000 // N)
    for i0 in range(0, len(rows), block):
        r_ = rows[i0:i0 + block]
        u = gam[None, :] - gam[r_, None]
        u[np.arange(len(r_)), r_] = 0.5
        k = zeta_lattice(u) if lattice else 1.0 / u
        k *= dgam[None, :] / (1j * N)
        k[np.arange(len(r_)), r_] = 0.0
        A[i0:i0 + block] = k
    return A


def fields(c, beta, m, N, lattice=True, rows=None, a=0.0):
    """returns theta, gamma, g and W at the target rows (default: all nodes)"""
    th, gam, dgam = curve(c, beta, m, N, a)
    if rows is None:
        rows = np.arange(N)
    A = kernel_matrix(gam, dgam, np.arange(N), lattice)        # g is needed at every node
    M = np.conj(dgam) / dgam
    diag = 1.0 / (1j * N)

    def P(p, Amat, r_):
        return p[r_] + Amat @ p - Amat.sum(1) * p[r_] + diag * ddtheta(p)[r_]

    g = P(M, A, np.arange(N))
    Wf = P(M * np.conj(g), A[rows], rows)
    return th[rows], gam, g, Wf


def half_sector_rows(m, N):
    """nodes with 0 < theta < pi/m (N must be a multiple of 2m); W is determined there by symmetry"""
    return np.arange(1, N // (2 * m))


def min_speed(c, beta, m, N=4096, a=0.0):
    _, _, dgam = curve(c, beta, m, N, a)
    return np.abs(dgam).min() / c


def response(c, beta, m, N, eps1, eps2, a=0.0):
    """effective scalar response of the periodic array (current lattice kind) by the second-kind integral equation
    for the transmission problem (independent check)"""
    th, gam, dgam = curve(c, beta, m, N, a)
    sp = np.abs(dgam)
    nu = -1j * dgam / sp
    d2 = ddtheta(dgam)
    kappa = (dgam.real * d2.imag - dgam.imag * d2.real).real / sp ** 3
    D = gam[:, None] - gam[None, :]
    np.fill_diagonal(D, 0.3)
    F = zeta_lattice(D) - np.pi * np.conj(D)             # doubly periodic combination (unit cell area)
    Kp = (-(1 / (2 * np.pi)) * F * nu[:, None]).real * sp[None, :] * (2 * np.pi / N)
    Kp[np.arange(N), np.arange(N)] = -kappa * sp / (2 * N)
    lam = (eps1 - eps2) / (eps1 + eps2)
    sig = np.linalg.solve(np.eye(N) / (2 * lam) + Kp, (-nu.real).astype(complex))
    Mx = (gam.real * sig * sp).sum() * 2 * np.pi / N
    return eps2 * (1 - Mx)


def law(f, r, eps1, eps2):
    t = (eps1 - eps2) / (eps1 + eps2)
    F = f * t / (1 - r * t * t)
    return eps2 * (1 + F) / (1 - F)


# ----------------------------------------------------------------------------- symmetric evaluation
def fields_sym(c, beta, m, N, lattice=True, a=0.0):
    """g and W on the half sector 0 <= theta <= pi/m, using the m-fold and mirror symmetries.
    N must be a multiple of 2m.  Returns theta, gamma (sector rows), g, W (sector rows)."""
    th, gam, dgam = curve(c, beta, m, N, a)
    n2 = N // (2 * m)
    rows = np.arange(n2 + 1)
    A = kernel_matrix(gam, dgam, rows, lattice)                 # (n2+1, N)
    M = np.conj(dgam) / dgam
    diag = 1.0 / (1j * N)
    rs = A.sum(1)
    g_s = M[rows] + A @ M - rs * M[rows] + diag * ddtheta(M)[rows]
    # extend g to all nodes:  g(omega z) = omega^{-2} g(z),  g(conj z) = conj g(z)
    idx = np.arange(N)
    per = N // m
    q = idx // per
    rem = idx % per
    mirror = rem > n2
    base = np.where(mirror, per - rem, rem)
    gb = g_s[base]
    gfull = np.where(mirror, np.conj(gb), gb)
    # mirrored node: theta = 2 pi (q+1)/m - theta''  ->  rotation index q+1
    qq = np.where(mirror, q + 1, q)
    gfull = gfull * np.exp(-2j * np.pi * 2 * qq / m)
    p = M * np.conj(gfull)
    W_s = p[rows] + A @ p - rs * p[rows] + diag * ddtheta(p)[rows]
    return th[rows], gam[rows], g_s, W_s


def curve_at(c, beta, m, theta, a=0.0):
    """gamma at arbitrary parameter values theta (no caching of the basis)"""
    theta = np.asarray(theta, float)
    a_, p_ = _rep(a)
    t = np.exp(-1j * m * theta)
    K = len(beta)
    tau, q = tau_fn(t, (a_, p_))
    if p_ > 0 or a_ == 0.0:
        E = tau[:, None] ** np.arange(1, K + 1)[None, :]
    else:
        H, nrm = _arnoldi(a_, abs(p_), K)
        E = np.empty((len(t), K), complex)
        E[:, 0] = tau / nrm[0]
        for j in range(K - 1):
            E[:, j + 1] = (tau * E[:, j] - E[:, :j + 1] @ H[:j + 1, j]) / nrm[j + 1]
    return c * np.exp(1j * theta) * (1 + E @ np.asarray(beta, float))


def min_gap_fine(c, beta, m, a=0.0, N=3072):
    """smallest distance between the solid and its lattice translates, refined: the closest pair of nodes is located
    on N nodes and the distance is then minimised over fine samples of the two boundary pieces around it"""
    th, gam, _ = curve(c, beta, m, N, a)
    if LATTICE_KIND in ("hex", "hex30"):
        rot = _RHO30 if LATTICE_KIND == "hex30" else 1.0
        vecs = [rot * A_HEX * _TAU_HEX ** k for k in range(6)]
    else:
        vecs = [1, 1j, -1, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    sector = np.arange(N // (2 * m) + 1)                      # by symmetry the closest pair has one point here
    best = (np.inf, 0, 0, 0)
    for lam in vecs:
        d = np.abs(gam[sector, None] - (gam[None, :] + lam))
        k = int(np.argmin(d)); i, j = divmod(k, N)
        if d[i, j] < best[0]:
            best = (float(d[i, j]), i, j, lam)
    d0, i, j, lam = best
    w = 4 * 2 * np.pi / N
    for _ in range(3):                                        # three rounds of local refinement
        ti = th[i] if _ == 0 else ti
        tj = th[j] if _ == 0 else tj
        si = ti + np.linspace(-w, w, 161); sj = tj + np.linspace(-w, w, 161)
        gi = curve_at(c, beta, m, si, a); gj = curve_at(c, beta, m, sj, a) + lam
        d = np.abs(gi[:, None] - gj[None, :])
        k = int(np.argmin(d)); ii, jj = divmod(k, 161)
        ti, tj, d0 = si[ii], sj[jj], float(d[ii, jj])
        w /= 20
    return d0


def is_simple(c, beta, m, a=0.0, P=None):
    """True if the closed curve does not cross itself (segment-intersection test on a polygon of P vertices).
    A solid need not be star-shaped about its centre; near the edge r = 1 - f on the turned triangular lattice it is not."""
    P = P or 2 * m * 200
    _, p, _ = curve(c, np.asarray(beta, float), m, P, a)
    q = np.roll(p, -1)
    orient = lambda a_, b_, c_: (np.conj(b_ - a_) * (c_ - a_)).imag
    hit = False
    for i0 in range(0, P, 256):                       # in blocks, to keep the temporaries small
        pi, qi = p[i0:i0 + 256, None], q[i0:i0 + 256, None]
        o1 = orient(pi, qi, p[None, :]); o2 = orient(pi, qi, q[None, :])
        o3 = orient(p[None, :], q[None, :], pi); o4 = orient(p[None, :], q[None, :], qi)
        d = (np.arange(i0, min(P, i0 + 256))[:, None] - np.arange(P)[None, :]) % P
        hit = hit or bool(((o1 * o2 < 0) & (o3 * o4 < 0) & (d > 1) & (d < P - 1)).any())
    return not hit


def min_gap(c, beta, m, a=0.0, N=1536):
    """smallest distance between the solid and its nearest lattice translates (current lattice kind)"""
    th, gam, _ = curve(c, beta, m, N, a)
    if LATTICE_KIND in ("hex", "hex30"):
        rot = _RHO30 if LATTICE_KIND == "hex30" else 1.0
        vecs = [rot * A_HEX * _TAU_HEX ** k for k in range(6)] + [rot * A_HEX * np.sqrt(3.0) * np.exp(1j * (np.pi / 6 + k * np.pi / 3)) for k in range(6)]
    else:
        vecs = [1, 1j, -1, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    best = np.inf
    for lam in vecs:
        d = np.abs(gam[:, None] - (gam[None, :] + lam))
        best = min(best, d.min())
    return float(best)
