"""Checks for the zero-bulk corner, its layer realization and rigid limits."""

import numpy as np
import sympy as sp

from verify_bounds import Q


def parameters(m, l, n):
    a = 1 / m
    H = 1 / (1 / l + a)
    c = 1 / (n - m) + a
    return a, H, c, a**2 * H / c


def check_slopes_and_bounds():
    p, H, c, a, u, s = sp.symbols("p H c a u s", nonzero=True)
    lam = a**2 * H / c
    Fh, Fd = H * (1 + lam * u), (1 + lam * s / 2) / c
    K = p * Fh / (1 - a * p * Fh)
    M = 1 / a + p * Fd / (1 - a * p * Fd)
    Ks, Ms = K.subs(u, 0), M.subs(s, 0)
    prefactor = ((Ms - 1 / a) / Ks)**2 / 2
    assert sp.factor(M.diff(s).subs(s, 0) / K.diff(u).subs(u, 0) - prefactor * H * c) == 0
    # The two physical slopes are ordered even when c and lambda are negative.
    gap = H * c * (1 / (1 - lam) - (1 - lam) / (1 - lam / 2))
    assert sp.factor(gap - a**2 * H**2 * (3 - 2 * lam) / ((1 - lam) * (2 - lam))) == 0

    half = Q(1, 2)
    for m, l, n, expected in [
        (1, 1, 2, (Q(1, 3), Q(4, 3), Q(3, 7), Q(2, 3))),
        (2, 1, 1, (Q(2, 5), Q(4, 3), -Q(100, 189), -Q(25, 72))),
        (1, sp.oo, 2, (Q(1), Q(4, 3), Q(2, 27), Q(2, 9))),
        (1, 1, sp.oo, (Q(1, 3), Q(2), Q(3, 2), Q(9, 2))),
    ]:
        m, l, n = map(sp.sympify, (m, l, n))
        a, H, c, lam = parameters(m, l, n)
        Ks, Ms = half * H / (1 - a * half * H), 1 / (half / m + half / n)
        factor = ((Ms - m) / Ks)**2 * H * c / 2
        assert (Ks, Ms, factor * (1 - lam) / (1 - lam / 2), factor / (1 - lam)) == expected
    for m, n, expected in [(1, 2, (Q(77, 57), Q(72, 53))),
                            (2, 1, (Q(532, 395), Q(192, 143)))]:
        m, n = Q(m), Q(n)
        a, H, c, lam = parameters(m, Q(1), n)
        K = Q(3, 8)
        u = (K / (half * (1 + a * K) * H) - 1) / lam
        bounds = []
        for s in (u * (1 - lam) / (1 - lam / 2),
                  u / ((1 - lam) * (1 + lam * u))):
            Fd = (1 + lam * s / 2) / c
            bounds.append(m + half * Fd / (1 - a * half * Fd))
        assert tuple(bounds) == expected

    t = sp.symbols("t", positive=True)
    a, H, c, lam = parameters(t, Q(1), Q(1))
    Ks, Ms = half * H / (1 - a * half * H), 1 / (half / t + half)
    factor = ((Ms - t) / Ks)**2 * H * c / 2
    assert tuple(sp.limit(x, t, sp.oo) for x in
                 (Ks, Ms, factor * (1 - lam) / (1 - lam / 2), factor / (1 - lam))) == (
                     Q(1, 2), Q(2), -Q(8, 3), -Q(1))


def laminate(first, second, share_first, q):
    """Energy minimization over the two compatible jump coordinates."""
    q1, q2 = q
    waves = sp.Matrix([[1, 0], [q1, -q2], [q2, q1]])
    jump = (first - second) * waves
    share_second = 1 - share_first
    acoustic = waves.T * (share_second * first + share_first * second) * waves
    return (share_first * first + share_second * second
            - share_first * share_second * jump * acoustic.inv() * jump.T)


def check_explicit_layers():
    f, g = Q(2, 5), Q(1, 5)
    p, cosine, sine = 1 - f, Q(3, 5), Q(4, 5)
    for m, l, n in [(Q(1), Q(3), Q(5)), (Q(2), Q(3, 2), Q(1))]:
        a, H, c, lam = parameters(m, l, n)
        matrix, core = sp.diag(0, m, m), sp.diag(l, n, n)
        plus = laminate(matrix, core, g, (cosine, sine))
        minus = laminate(matrix, core, g, (cosine, -sine))
        grain = laminate(plus, minus, Q(1, 2), (1, 0))
        s = g
        for sign in (1, -1):
            added = (f - g - sign * g * cosine) / 2
            grain = laminate(matrix, grain, added / (1 - s), (sign, 0))
            s += added
        assert s == f
        b = 1 - g + g * cosine
        Ah, Ad = 1 / l + f * a, 1 / (n - m) + f * a
        predicted = sp.diag(p / (Ah - g**2 * a**2 * sine**2 / c),
                            m + p / Ad,
                            m + p / (Ad - g**2 * a**2 * H * sine**2 / (1 - lam * b**2)))
        assert grain == predicted
    bulk, shear1, shear2 = sp.symbols("bulk shear1 shear2", positive=True)
    aggregate = bulk / (sp.sqrt((1 + bulk / shear1) * (1 + bulk / shear2)) - 1)
    assert sp.simplify(aggregate.diff(shear2).subs(shear2, shear1)) == Q(1, 2)
    assert sp.simplify(aggregate.diff(bulk).subs(shear2, shear1)) == 0


def check_prescribed_bulk():
    from verify_planar_branch_laminates import bulk_edge_grain
    from verify_planar_matrix_tangents import coefficient, shifted

    K = Q(3, 8)
    f = Q(1, 2)
    Ks, Ms, Ko, Mo = Q(1, 3), Q(4, 3), Q(2, 5), Q(26, 19)
    grain = bulk_edge_grain((Q(1), Q(2)), (Q(0), Q(1)), f)
    assert grain == sp.diag(Ko, Q(116, 85), Q(116, 85))

    def interpolate(matrix, core):
        k, m = matrix
        l, n = core
        share = sp.cancel((1 / (K + m) - 1 / (l + m)) / (1 / (k + m) - 1 / (l + m)))
        assert sp.simplify(shifted(k, l, share, m) - K) == 0
        return shifted(m, n, share, k * m / (k + 2 * m))

    assert interpolate((Ko, grain[1, 1]), (Ks, Ms)) == Q(137460, 101591)
    assert interpolate((Ks, Ms), (Ko, Mo)) == Q(4260, 3143)
    h, g = Q(3, 8), Q(25, 64)
    b = 1 - g + g * Q(7, 25)
    assert g * Q(24, 25) == h and b == Q(23, 32) and g * Q(7, 25) == f - g
    A = f / (Q(3, 2) - h**2 / 2)
    N = 1 + f / (Q(3, 2) - h**2 / (2 * (1 - b**2 / 4)))
    assert (A, N) == (Q(64, 183), Q(4564, 3375))
    Mgrain = A / (sp.sqrt((1 + A / Ms) * (1 + A / N)) - 1)
    improved = sp.simplify(interpolate((A, Mgrain), (Ko, Mo)))
    assert improved > Q(169467, 125000) > Q(4260, 3143)

    for k, m, l, n, gamma, expected in [(0, 1, 1, 2, Q(2, 7), Q(73, 54)),
                                        (1, 2, 0, 1, -Q(3, 2), Q(19, 14))]:
        k, m, l, n = map(Q, (k, m, l, n))
        a = 1 / (k + m)
        R = coefficient(k, m, l, n)
        if l > k:
            gamma_value = (l - k) * (k + m) / (l + m) - R / (2 / (n - m) + 1 / m + a)
        else:
            gamma_value = -(1 / m - a) / a**2
        assert sp.factor(gamma - gamma_value) == 0
        K0 = shifted(k, l, f, m)
        M0 = shifted(m, n, f, k * m / (k + 2 * m))
        tau = 1 / (K0 - k) - 1 / (K - k)
        assert m + 1 / (1 / (M0 - m) - R * tau / (2 * (1 - gamma * tau))) == expected


def check_physical_bound():
    f, l, m, n, d = sp.symbols("f l m n d", positive=True)
    p = 1 - f
    Ks, Ms = p * l * m / (f * l + m), m * n / (f * n + p * m)
    Ko = p * l * n / (f * l + n)
    shear_shift = l * n / (l + 2 * n)
    Mo = 1 / (f / (m + shear_shift) + p / (n + shear_shift)) - shear_shift
    R, gamma = l * (l + n) * m / (n**2 * (n - m)), -l * (l + n) / n
    tau = f * (1 / (Ko - l) - 1 / (Ks + d - l))
    cap = n + 1 / (1 / (Mo - n) - R * tau / (2 * f * (1 - gamma * tau / p)))
    A = n**2 * (n - m) * (f * l + m)**2 / (2 * l * m * (l + n) * (f * n + p * m)**2)
    numerator = 2 * f * p * l * m + f * (1 + f) * l * n + p * (1 + 2 * f) * m * n + 2 * f**2 * n**2
    B = (f * l + m) * numerator / (2 * f * p * l * m * (l + n) * (f * n + p * m))
    assert sp.factor(cap - Ms - A * d / (1 + B * d)) == 0
    at_opposite = n * (f * l + m) * (p * l * m + (1 + f) * l * n + 2 * p * m * n + 2 * f * n**2)
    assert sp.factor((1 + B * (Ko - Ks)) * 2 * m * (l + n) * (f * l + n) * (f * n + p * m) - at_opposite) == 0
    a, H, c, lam = parameters(m, l, n)
    assert sp.factor(A - ((Ms - m) / Ks)**2 * H * c / (2 * (1 - lam))) == 0
    inv_l, inv_n = sp.symbols("inv_l inv_n", positive=True)
    scaled_slope = sp.cancel(((1 - lam) * A).subs({l: 1 / inv_l, n: 1 / inv_n}))
    assert sp.factor(scaled_slope.subs({inv_l: 0, inv_n: 0}) - Q(1, 2)) == 0


def check_radial_mode():
    r, b, t = sp.symbols("r b t", positive=True)
    h = 2 * b**2 / r**2 - 1
    w = b**2 / r**2
    assert sp.integrate(b * h, (b, 0, r)) == 0
    mean_inside = 2 * sp.integrate(t * h.subs(b, t), (t, 0, b)) / b**2
    assert sp.factor(h - mean_inside - w) == 0
    assert sp.integrate(b * (h**2 - w**2), (b, 0, r)) == 0
    # Model of the disk compression on (conjugate w, h, w) with exterior removed.
    shift = sp.Matrix([[0, 0, 0], [1, 0, 0], [0, 1, 0]])
    q1, q2 = (shift + shift.T) / 2, (shift - shift.T) / (2 * sp.I)
    theta = sp.symbols("theta", real=True)
    q = theta * sp.Matrix.vstack(q1, q2)
    C, L = q.H * q, q * q.H
    assert C == theta**2 * sp.diag(Q(1, 2), 1, Q(1, 2))
    v = q[:, 1]
    assert L * v == theta**2 * v
    assert sp.diag(C, C) * v == theta**2 * v / 2

    # The continuous cutoff potential matches in value and has the stated derivatives.
    z, zb = sp.symbols("z zbar", nonzero=True)
    inside, outside = z**3 / (3 * r**2), r**4 / (3 * zb**3)
    assert sp.factor((inside - outside).subs(zb, r**2 / z)) == 0
    assert inside.diff(z) == z**2 / r**2 and inside.diff(zb) == 0
    assert outside.diff(z) == 0


def check_sampled_disk():
    # The continuum proof controls the annulus error analytically. This finite
    # torus check also sees the discretization error at the two disk boundaries.
    size, radius, outer, theta = 225, .09, .40, .94
    grid = (np.arange(size) - (size - 1) / 2) / size
    x, y = np.meshgrid(grid, grid, indexing="ij")
    squared = x**2 + y**2
    disk = squared <= radius**2
    root = np.sqrt(np.where(disk, theta, np.where(squared <= outer**2, 0, theta * (radius / outer)**2)))
    w = (x + 1j * y)**2 * disk / radius**2
    kx, ky = np.meshgrid(np.fft.fftfreq(size), np.fft.fftfreq(size), indexing="ij")
    length = kx**2 + ky**2
    length[0, 0] = 1
    symbol = (kx + 1j * ky)**2 / length

    def transform(field, multiplier):
        return root * np.fft.ifft2(multiplier * np.fft.fft2(root * field))

    def C(field):
        return (transform(transform(field, symbol), symbol.conj())
                + transform(transform(field, symbol.conj()), symbol)) / 2

    def L(field):
        return transform(transform(field, symbol.conj()).real, symbol)

    def quadratic_resolvent(operator, lam):
        term, result = w.copy(), w.copy()
        for _ in range(17):
            term = lam * operator(term)
            result += term
        return np.sum(w.conj() * result).real

    lam = .25
    ratio = quadratic_resolvent(C, lam) / quadratic_resolvent(L, lam)
    disk_limit = (1 - lam * theta**2) / (1 - lam * theta**2 / 2)
    assert abs(ratio - disk_limit) < .009


def check_periodic_compression():
    # Independent FFT cell calculation on a smooth sixfold concentration, in a
    # triangular lattice. Integer waves (1,0), (0,1), (1,-1) have equal lengths.
    size = 19
    coordinates = np.arange(size) / size
    y1, y2 = np.meshgrid(coordinates, coordinates, indexing="ij")
    x = 0.48 + 0.10 * (np.cos(2 * np.pi * y1) + np.cos(2 * np.pi * y2)
                       + np.cos(2 * np.pi * (y1 - y2)))
    root = np.sqrt(x)
    p = x.mean()
    indices = np.fft.fftfreq(size) * size
    j, k = np.meshgrid(indices, indices, indexing="ij")
    kx, ky = j + k / 2, np.sqrt(3) * k / 2
    squared = kx**2 + ky**2
    squared[0, 0] = 1
    symbols = ((kx**2 - ky**2) / squared, 2 * kx * ky / squared)

    def component(field, which):
        coeff = np.fft.fft2(root * field)
        return root * np.fft.ifft2(symbols[which] * coeff).real

    def Qop(field):
        return np.stack([component(field, i) for i in range(2)])

    def adjoint(fields):
        return component(fields[0], 0) + component(fields[1], 1)

    def inverse_shifted(operator, rhs, lam):
        # Richardson iteration with the spectral bounds 0 <= C,L <= I.
        step = 1 / (1 + max(0, -lam))
        result = rhs.copy()
        for _ in range(200):
            residual = rhs - result + lam * operator(result)
            if np.linalg.norm(residual) < 1e-13 * np.linalg.norm(rhs):
                return result
            result += step * residual
        raise AssertionError("Shifted positive operator failed its residual test.")

    def C(field):
        return adjoint(Qop(field))

    def L(fields):
        return Qop(adjoint(fields))

    v = Qop(root / np.sqrt(p))
    z = (v * v).sum(axis=0).mean()
    for lam in (0.82, -2.4):
        u = (v * inverse_shifted(L, v, lam)).sum(axis=0).mean()
        s = sum((row * inverse_shifted(C, row, lam)).mean() for row in v)
        assert u > 0 and s > 0
        left, right = (1 - lam) / (1 - lam / 2), 1 / ((1 - lam) * (1 + lam * u))
        assert min(left, right) <= s / u <= max(left, right)
        assert np.sign(lam) * (u - z / (1 - lam * z)) > 0


def check_rigid_limits():
    f, m, x, delta, g = sp.symbols("f m x delta g", positive=True)
    p = 1 - f
    # Rationalize the limiting product for the case g=f/2 and x -> infinity.
    M2 = m + p * m / (f - g**2 * x / (1 + g * x))
    K, M = p * m / f, m / f
    M2_end = sp.limit(M2.subs(g, f / 2), x, sp.oo)
    assert sp.factor((1 + K / M) * (1 + K / M2_end) - (1 + 2 * p)) == 0
    assert sp.factor(M2.diff(x).subs(x, 0) / 2 - p * m * g**2 / (2 * f**2)) == 0
    # Limiting deviations from the *finite* K_s and M_s, with sin^2(alpha)=delta*x.
    b = 1 - g + g * sp.sqrt(1 - delta * x)
    assert sp.simplify(sp.limit((1 - (1 - delta) * b**2) / delta, delta, 0)
                       - 1 - g * x) == 0
    l, n = sp.symbols("l n", positive=True)
    _, _, _, lam = parameters(m, l, n)
    assert sp.factor(1 - lam - m * (l + n) / ((l + m) * n)) == 0
    b = 4 * m / 3
    Kh = 1 / (f / b + p / (l + b)) - b
    assert sp.factor(Kh - p * b * l / (b + f * l)) == 0
    example = {f: Q(1, 2), l: 1, m: 1}
    assert tuple(sp.sympify(y).subs(example) for y in
                 (Kh, p * l, m * (1 + 2 * p / 3) / f)) == (Q(4, 11), Q(1, 2), Q(8, 3))

    first_k, b = sp.symbols("first_k b", positive=True)
    difference = 1 / (f / (first_k + b) + p / (l + b)) - 1 / (f / b + p / (l + b))
    assert sp.factor(difference - f * (l + b)**2 * first_k / ((f * l + b) * (f * l + b + p * first_k))) == 0
    # At equal fractions the cubic diagonal and off-diagonal shears tend to 3 and 5/2.
    cubic = (1 + 1 / Q(1, 2), 1 + 1 / Q(2, 3))
    assert cubic == (Q(3), Q(5, 2))
    axial, off_axis = cubic
    arithmetic = (axial + off_axis) / 2
    floor = 5 / (1 / axial + 2 / off_axis + 2 / arithmetic)
    assert Q(8, 3) < floor == Q(825, 307) < Q(27, 10)


def verify_planar_zero_bulk_corner():
    check_slopes_and_bounds()
    check_explicit_layers()
    check_prescribed_bulk()
    check_physical_bound()
    check_radial_mode()
    check_sampled_disk()
    check_periodic_compression()
    check_rigid_limits()
    print("Zero-bulk corner: both planar slopes, explicit oblique layers, disk mode, "
          "periodic resolvents and rigid limits checked.")


if __name__ == "__main__":
    verify_planar_zero_bulk_corner()
