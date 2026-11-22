# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Validate the simply connected quarter-area extremizer described in STAR_SOLID.md."""

from contextlib import contextmanager
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np
from flint import acb, acb_poly, arb, ctx, fmpz_mat, fmpz_poly

import quarter_kernel as qk

STRIP = F(21, 20)
COSINE_INTEGERS = [
    int(s)
    for s in Path(__file__).with_name("star_solid_profile.txt").read_text().splitlines()
]
CURVE_DEN = 2 * 10**20


def curve_coefficients(integers, step):
    curve = {1: CURVE_DEN}
    for j, coefficient in enumerate(integers, 1):
        curve[1 + step * j] = curve[1 - step * j] = coefficient
    return curve


def divided_difference(curve):
    terms = {}
    for k, c in curve.items():
        if k > 0:
            for i in range(k):
                terms[i, k - 1 - i] = c
        else:
            for j in range(-k):
                terms[-1 - j, k + j] = -c
    return terms


CURVE = curve_coefficients(COSINE_INTEGERS, 4)
DIVISOR = divided_difference(CURVE)


@lru_cache(None)
def weight(k):
    x = STRIP**k
    return qk.ceildiv((1 << 40) * x.numerator, x.denominator)


def inverse_trial(divisor, denominator, symmetry, weight_fn=weight):
    """Bound the residual and norm of a finite bivariate Laurent inverse trial."""
    n = 1024
    samples = np.zeros((n, n))
    for (i, j), c in divisor.items():
        samples[i % n, j % n] = c / denominator
    inverse_coefficients = np.fft.fft2(1 / (np.fft.ifft2(samples) * n * n)).real / n**2
    scale = 1 << 66
    d = 156
    q = {
        (i, j): round(float(inverse_coefficients[i % n, j % n]) * scale)
        for i in range(-d, d + 1)
        for j in range(-d, d + 1)
        if (i + j) % symmetry == 0
    }
    low = min(min(i, j) for i, j in divisor)
    high = max(max(i, j) for i, j in divisor)
    stride = high - low + 1 + 2 * d

    def pack(table, origin, last):
        enc = [0] * ((last - origin) * stride + last - origin + 1)
        for (i, j), x in table.items():
            enc[(i - origin) * stride + j - origin] = x
        return fmpz_poly(enc)

    z = (pack(divisor, low, high) * pack(q, -d, d)).coeffs()
    offset = d - low
    z[offset * stride + offset] -= denominator * scale
    ws = [weight_fn(k) for k in range(2 * max(offset, stride) + 1)]
    err = sum(
        abs(int(val)) * ws[abs(ind // stride - offset) + abs(ind % stride - offset)]
        for ind, val in enumerate(z)
        if val
    )
    err = F(err, 2**40 * denominator * scale)
    trial_norm = F(
        sum(abs(c) * ws[abs(i) + abs(j)] for (i, j), c in q.items()), 2**40 * scale
    )
    return err, trial_norm


def strip_inverse_bound():
    err, trial_norm = inverse_trial(DIVISOR, CURVE_DEN, 4)
    print(
        "Strip inverse defect and trial norm", float(err), float(trial_norm), flush=True
    )
    assert err < F(27, 1000) and trial_norm < F(773, 100)
    return trial_norm / (1 - err)


TAU = 1 + F(1, 512)
SIGMA = qk.SIGMA
KERNEL_GRID = 3072
LATTICE_TERMS = 70
KERNEL_BITS = 112
TARGET = F(15, 32)
MEAN_SQUARE = 1 + sum(F(a, 10**20) ** 2 for a in COSINE_INTEGERS) / 2


def arb_fraction(x):
    return arb(x.numerator) / x.denominator


def scalar_interval(a):
    c = a.coeff.get((0, 0), 0)
    return arb(arb((c, -125)), arb((a.error, -125)))


@contextmanager
def arithmetic_context():
    previous = ctx.prec, qk.NU, qk.CAP, qk.SMALL
    ctx.prec, qk.NU, qk.CAP, qk.SMALL = 180, TAU, 1350, 1 << 8
    qk.weight.cache_clear()
    try:
        yield
    finally:
        ctx.prec, qk.NU, qk.CAP, qk.SMALL = previous
        qk.weight.cache_clear()


def kernel_bound():
    """Bound the regular Cauchy kernel on the product of the two annuli."""
    inv = strip_inverse_bound()
    numerator_norm = F(
        sum(abs(j * x) * weight(abs(i) + abs(j)) for (i, j), x in DIVISOR.items()),
        2**40 * CURVE_DEN,
    )
    tangent = F(
        sum(abs(k * c) * weight(abs(k)) for k, c in CURVE.items()), 2**40 * CURVE_DEN
    )
    delta, eisenstein = qk.lattice_data(MEAN_SQUARE, LATTICE_TERMS)
    pmax = (
        2
        * delta.upper()
        * STRIP
        * (
            1
            + sum(
                F(abs(a), 2 * 10**20) * (STRIP ** (4 * k) + STRIP ** (-4 * k))
                for k, a in enumerate(COSINE_INTEGERS, 1)
            )
        )
    )
    assert pmax < F(983, 1000) and delta.upper() < F(267, 1000)
    bound = numerator_norm * inv + 12 * tangent * delta.upper() / (
        1 - F(983, 1000) ** 4
    )
    assert bound < 3000
    return delta, eisenstein, 3000


def grid_values(c, n):
    coeff = [acb(0)] * n
    for k, x in c.items():
        coeff[k % n] = arb_fraction(x)
    return [x * n for x in acb.dft(coeff, inverse=True)]


def interpolate_kernel(
    curve, delta_interval, regular, symmetry, sup, lattice_tail, strip=STRIP
):
    """Enclose all Laurent coefficients by interval sampling and an analytic tail."""
    n = KERNEL_GRID
    period = n // symmetry
    gamma = {k: F(c, CURVE_DEN) for k, c in curve.items()}
    z = grid_values(gamma, n)
    t = grid_values({k: k * c for k, c in gamma.items()}, n)
    second = grid_values({k: k * (k - 1) * c for k, c in gamma.items()}, n)
    w = grid_values({1: F(1)}, n)
    # Each row is the source DFT in the variable v/w. Reflection supplies
    # the second half of the target angles.
    rows = []
    for a in range(period // 2 + 1):
        samples = []
        for b in range(n):
            l = (a + b) % n
            d = z[l] - z[a]
            p = delta_interval * d
            plane = t[l] / d - w[l] / (w[l] - w[a]) if b else second[a] / (2 * t[a])
            samples.append(plane + t[l] * regular(p))
        rows.append(acb.dft(samples))
    # The input coefficients are real. Rotation forces i+j divisible by the rotation order.
    # Centre every (i,j) in the N by N square before computing its weight.
    scale = arb((1, KERNEL_BITS)) / (n * period)
    data = {}
    for j in range(-n // 2, n // 2):
        col = [row[j % n] for row in rows]
        col += [x.conjugate() for x in col[-2:0:-1]]
        freq = acb.dft(col)
        for a, x in enumerate(freq):
            i = (symmetry * a - j + n // 2) % n - n // 2
            y = x.real * scale
            m = int(y.mid().floor().unique_fmpz())
            if abs(m) < 3:
                m = 0
            assert abs(y - m) < 5
            if m:
                data[i, j] = m << (125 - KERNEL_BITS)
    x = TAU / strip
    alias = 8 * sup * x ** (n // 2) * (1 + x) / (1 - x) ** 2
    # Real-sample error from the zeta tail has the same absolute bound in
    # each DFT coefficient. The sampled analytic kernel has exact symmetries.
    noise = n * n * TAU**n * (lattice_tail + F(5, 1 << KERNEL_BITS))
    error = alias + noise
    print(
        "Kernel coefficient count and Wiener error", len(data), float(error), flush=True
    )
    return qk.Poly(data).inflate(error)


def square_profile_kernel(curve, delta, eisenstein, sup, p, strip=STRIP):
    """Enclose the square-lattice kernel for a radial reference curve."""
    delta_interval = scalar_interval(delta)
    series = acb_poly(
        [
            scalar_interval(eisenstein[k] - eisenstein[k - 1])
            for k in range(1, LATTICE_TERMS + 1)
        ]
    )

    def regular(p):
        p2 = p * p
        p4 = p2 * p2
        return -delta_interval * p2 * p * series(p4) / (1 - p4)

    gamma = {k: F(c, CURVE_DEN) for k, c in curve.items()}
    assert 2 * delta.upper() * sum(map(abs, gamma.values())) < p
    tangent_norm = sum(abs(k * c) for k, c in gamma.items())
    k = LATTICE_TERMS + 1
    tail = (
        tangent_norm
        * delta.upper()
        * 24
        * p ** (4 * k - 1)
        / (4 ** (k - 2) * (1 - p**4 / 4) * (1 - p**4))
    )
    return interpolate_kernel(curve, delta_interval, regular, 4, sup, tail, strip)


def enclose_kernel():
    delta, eisenstein, sup = kernel_bound()
    kernel = square_profile_kernel(CURVE, delta, eisenstein, sup, F(92, 100))
    assert F(kernel.error, qk.UNIT) < F(5, 10**24)
    return kernel


LIMIT = 256
HIGH_MODE = 1024
PADDING = 256
SYMBOL_BAND = 112
DERIVATIVE_SCALE = 1 << 48
INVERSE_SCALE = 1 << 55


def inverse_trace(p):
    n = 2048
    c = np.zeros(n)
    for (i, _), v in p.coeff.items():
        c[i % n] += v / qk.UNIT
    proposed = np.fft.fft(1 / (np.fft.ifft(c) * n)).real / n
    r = qk.Poly(
        {
            (i, 0): int(float(proposed[i % n]) * qk.UNIT)
            for i in range(-n // 2, n // 2)
            if abs(proposed[i % n]) > 1e-16
        }
    )
    one = qk.scalar(1)
    for _ in range(2):
        d = one - p * r
        assert d.upper() < F(1, 1000)
        r = (r + r * d).mid()
    d = (one - p * r).upper()
    assert d < F(1, 10**25)
    return r.inflate(r.upper() * d / (1 - d))


def log_derivative(p):
    assert p.weighted and SIGMA / (TAU - SIGMA) < 513
    return qk.Poly(
        {(i, j): i * c for (i, j), c in p.coeff.items()}, 513 * p.error, False
    )


def rounded(p, limit):
    p = p.working(limit)
    step = qk.UNIT // DERIVATIVE_SCALE
    coeff = {k: ((v + step // 2) // step) * step for k, v in p.coeff.items()}
    loss = qk.norm({k: v - coeff[k] for k, v in p.coeff.items()}, False)
    return qk.Poly(coeff, p.error + loss, False)


def fields(kernel, curve=CURVE, step=4, include_mean_residual=False, target=TARGET):
    rad = qk.rational_poly({(k - 1, 0): F(c, CURVE_DEN) for k, c in curve.items()})
    tangent = qk.rational_poly({(k, 0): F(k * c, CURVE_DEN) for k, c in curve.items()})
    rec = inverse_trace(tangent)
    m = -tangent.conjugate() * rec

    def project(p):
        return p.project(False) + kernel.apply_kernel(p)

    g = project(m)
    w = project(m * g.conjugate())
    residual = (w - qk.scalar(target)).upper()
    position = qk.rational_poly({(k, 0): F(c, CURVE_DEN) for k, c in curve.items()})
    mean_field = position.conjugate() * tangent
    if include_mean_residual:
        average = mean_field * g
        residual += F(abs(average.coeff.get((0, 0), 0)) + average.error, qk.UNIT)
    print("Strong field residual", float(residual), flush=True)
    data = {}
    for label, p in (("1", qk.scalar(1)), ("g", g)):
        factor = rad * rec * p.conjugate()
        data["L" + label] = rounded((rec * factor).scaled(2), LIMIT)
        data["B" + label] = rounded(
            (rec.working() * log_derivative(factor)).scaled(2), LIMIT
        )
    par = qk.rational_poly({(1, 0): 1}, False)
    data["V"] = rounded(par * rec.working() * log_derivative(w), LIMIT)
    data["M"] = rounded(m, LIMIT)
    data["R"] = rounded(rad, LIMIT)
    data["K"] = rounded(kernel, LIMIT)
    data["mean_shape"] = rounded((rad * g).scaled(2), LIMIT)
    data["mean_field"] = rounded(mean_field, LIMIT)
    data["centroid"] = rounded(position * rad, LIMIT)
    # The parametrix is a proposal. Its pointwise multiplier defect is
    # measured below on the rounded polynomial itself.
    l = data["Lg"]
    vec = np.zeros(2048)
    for (i, _), c in l.coeff.items():
        vec[i % 2048] = c / qk.UNIT
    approx = np.fft.fft(2 / (np.fft.ifft(vec) * 2048)).real / 2048
    symbol = qk.Poly(
        {
            (i, 0): round(float(approx[i % 2048]) * DERIVATIVE_SCALE)
            * (qk.UNIT // DERIVATIVE_SCALE)
            for i in range(-SYMBOL_BAND, SYMBOL_BAND + 1, step)
        },
        weighted=False,
    )
    return residual, data, symbol


def derivative_bounds(data, include_mean=False, include_centroid=False):
    """Bound both the derivative norm and the error charged to coefficient enclosures."""

    def pair(p):
        return F(p.size, qk.UNIT), F(p.error, qk.UNIT)

    def add(a, b):
        return a[0] + b[0], a[1] + b[1]

    def mul(a, b):
        return a[0] * b[0], a[1] * (b[0] + b[1]) + a[0] * b[1]

    def source(label):
        x, y = pair(data["L" + label]), pair(data["B" + label])
        return max(x[0], y[0]), max(x[1], y[1])

    k = data["K"]
    col = {}
    for (i, j), v in k.coeff.items():
        col[j] = col.get(j, 0) + abs(v) * qk.weight(abs(i), False)
    # The incoming weight is at least one.
    proj = (1 + F(max(col.values()), qk.UNIT * qk.WEIGHT_UNIT), F(k.error, qk.UNIT))
    dg = mul(proj, source("1"))
    inside = add(source("g"), mul(pair(data["M"]), dg))
    out = add(mul(proj, inside), pair(data["V"]))
    area = pair(data["R"])
    out = add(out, (2 * area[0], 2 * area[1]))
    if include_mean:
        mean = add(pair(data["mean_shape"]), mul(pair(data["mean_field"]), dg))
        out = add(out, mean)
    if include_centroid:
        out = add(out, pair(data["centroid"]))
    return out[0] + out[1], out[1]


def high_mode_bounds(data, symbol):
    assert HIGH_MODE - SYMBOL_BAND > 3 * LIMIT
    symbol_norm = symbol.upper()
    inv = symbol_norm * (1 + F(1, HIGH_MODE - SYMBOL_BAND))
    principal = (data["Lg"].mid() * symbol).scaled(F(1, 2)) - qk.scalar(
        1, weighted=False
    )
    lower = data["Bg"].mid().upper() / 2 + data["V"].mid().upper()
    high = principal.upper() + lower * symbol_norm / (HIGH_MODE - SYMBOL_BAND)
    return inv, high


def source_column(k, leading, lower, sign=1):
    # For a cosine store twice the Laurent series. For a sine store 2i times it.
    out = {}
    for p, c in leading.items():
        out[p + k] = out.get(p + k, 0) + k * c
        out[p - k] = out.get(p - k, 0) - sign * k * c
    for p, c in lower.items():
        out[p + k] = out.get(p + k, 0) + c
        out[p - k] = out.get(p - k, 0) + sign * c
    return {i: c for i, c in out.items() if c}


def convolve(a, b):
    if not a or not b:
        return {}

    def pack(x):
        return fmpz_poly([x.get(i, 0) for i in range(min(x), max(x) + 1)])

    offset = min(a) + min(b)
    return {offset + i: int(c) for i, c in enumerate((pack(a) * pack(b)).coeffs()) if c}


def mode_layout(residue, sine, rectangular=False):
    """Shape frequencies, trace frequencies and scalar row in one symmetry block."""
    top = HIGH_MODE + PADDING
    if residue == 1:
        # Both third-harmonic coefficients are prescribed. Fix translations
        # by imposing the two real centroid conditions in the odd blocks.
        inputs = [k for k in range(1, top + 1, 2) if k != 3]
        return inputs, range(1, top + 2 * LIMIT + 1, 2), ("centroid",)
    if rectangular:
        output = range(2 if sine else 0, top + 2 * LIMIT + 1, 2)
        inputs = [
            n for n in range(2 if sine else 0, top + 1, 2) if not (sine and n == 4)
        ]
        return inputs, output, ("mean",) if sine else ("area", "mean")
    if residue == 2:
        first_input, first_output, scalar = 2, 2, ("mean",)
    elif sine:
        # The sine coefficient at four is the free parameter of the family.
        first_input, first_output, scalar = 8, 4, ()
    else:
        first_input, first_output, scalar = 0, 0, ("area",)
    return (
        range(first_input, top + 1, 4),
        range(first_output, top + 2 * LIMIT + 1, 4),
        scalar,
    )


def derivative_matrix(data, residue=0, sine=False, rectangular=False, input_mode=None):
    """Form exact columns including all output rows of the finite multipliers."""
    input_modes, output_modes, scalars = mode_layout(residue, sine, rectangular)
    if input_mode is not None:
        input_modes = (input_mode,)
    sign = -1 if sine else 1
    step = qk.UNIT // DERIVATIVE_SCALE
    d = {
        s: {i: c // step for (i, _), c in p.coeff.items()}
        for s, p in data.items()
        if s != "K"
    }
    kernel = {}
    for (i, j), c in data["K"].coeff.items():
        kernel.setdefault(-j, []).append((i, c // step))

    def project(x):
        out = {i: c * DERIVATIVE_SCALE for i, c in x.items() if i >= 0}
        for b, y in x.items():
            for i, c in kernel.get(b, ()):
                out[i] = out.get(i, 0) + c * y
        return {i: c for i, c in out.items() if c}

    columns = []
    scale = 2 * DERIVATIVE_SCALE**4
    for n in input_modes:
        first = project(source_column(n, d["L1"], d["B1"], sign))
        # Conjugation changes the sign of the imaginary coefficient in a sine column.
        inside = convolve(d["M"], {-i: sign * x for i, x in first.items()})
        for i, x in source_column(n, d["Lg"], d["Bg"], sign).items():
            inside[i] = inside.get(i, 0) + x * DERIVATIVE_SCALE**2
        out = project(inside)
        for i, x in source_column(n, {}, d["V"], sign).items():
            out[i] = out.get(i, 0) + x * DERIVATIVE_SCALE**3
        column = []
        if "area" in scalars:
            column.append(
                (d["R"].get(n, 0) + d["R"].get(-n, 0)) * (scale // DERIVATIVE_SCALE)
            )
        if "mean" in scalars:
            boundary = d["mean_shape"].get(-n, 0) + sign * d["mean_shape"].get(n, 0)
            interior = sum(d["mean_field"].get(-i, 0) * x for i, x in first.items())
            column.append(boundary * DERIVATIVE_SCALE**3 + interior * DERIVATIVE_SCALE)
        if "centroid" in scalars:
            moment = d["centroid"].get(-n, 0) + sign * d["centroid"].get(n, 0)
            column.append(moment * DERIVATIVE_SCALE**3)
        modulus = 2 if rectangular or residue == 1 else 4
        assert all(
            (i - residue) % modulus == 0 and abs(i) <= output_modes[-1]
            for i, x in out.items()
            if x
        )
        for i in output_modes:
            value = out.get(i, 0)
            if i:
                value += sign * out.get(-i, 0)
            column.append(value)
        columns.append(column)
    return columns, scale


def low_mode_bounds(data, residue=0, sine=False, rectangular=False):
    """Propose padded inverse columns and verify their products with integers."""
    cols, scale = derivative_matrix(data, residue, sine, rectangular)
    input_modes, output_modes, scalars = mode_layout(residue, sine, rectangular)
    n = len(cols)
    low = len(scalars) + sum(k <= HIGH_MODE for k in output_modes)
    square = np.array([[x / scale for x in c[:n]] for c in cols]).T
    guess = np.linalg.solve(square, np.eye(n, low))
    b = [[round(float(x) * INVERSE_SCALE) for x in row] for row in guess]
    product = (fmpz_mat(cols).transpose() * fmpz_mat(b)).transpose().tolist()
    output_weights = ([qk.WEIGHT_UNIT] * len(scalars)) + [
        qk.weight(k, False) for k in output_modes
    ]
    shape_weights = [(1 + k) * qk.weight(k, False) for k in input_modes]
    inv = 0
    defect = 0
    for j, row in enumerate(product):
        row[j] -= INVERSE_SCALE * scale
        inv = max(inv, sum(abs(b[k][j]) * shape_weights[k] for k in range(n)))
        defect = max(defect, sum(abs(int(t)) * w for t, w in zip(row, output_weights)))
    return F(inv, INVERSE_SCALE * qk.WEIGHT_UNIT), F(
        defect, INVERSE_SCALE * scale * qk.WEIGHT_UNIT
    )


def analytic_bound(include_mean=False):
    radius = F(1, 20)
    # The strip bound puts the reference divided-difference inverse norm below 12. Moving the radial graph by h changes D by <= sigma^2 ||h||.
    inverse = 12 / (1 - 12 * SIGMA**2 * radius)
    radius_norm = 1 + sum(
        abs(F(a, 10**20)) * F(qk.weight(4 * k, False), qk.WEIGHT_UNIT)
        for k, a in enumerate(COSINE_INTEGERS, 1)
    )
    tangent = SIGMA**2 * (
        radius
        + sum(
            abs(F(k * x, CURVE_DEN)) * F(qk.weight(abs(k), False), qk.WEIGHT_UNIT)
            for k, x in CURVE.items()
        )
    )
    delta = F(267, 1000)
    p = 2 * delta * SIGMA * (radius_norm + radius)
    assert p < 1
    field = tangent * (inverse + 12 * delta * p**3 / (1 - p**4))
    area = (radius_norm + radius) ** 2 + MEAN_SQUARE
    if include_mean:
        # Bound each of the two analytically continued complex-conjugate fields.
        # The output counts sine and cosine amplitudes, and both mean components.
        mean = SIGMA * (radius_norm + radius) * tangent * field
        return area + 2 * (field**2 + TARGET) + 2 * mean
    return area + field**2 + TARGET


def check_geometry(distance):
    # x = cos(4 theta). The derivative of T_j with respect to x is j U_(j-1).
    coefficients = [F(a, 10**20) for a in COSINE_INTEGERS]
    derivative_coeffs = [arb_fraction(j * a) for j, a in enumerate(coefficients, 1)]
    derivative_lipschitz = sum(
        abs(a) * j**2 * (j - 1) ** 2 for j, a in enumerate(coefficients, 1)
    )
    grid = 1024
    for l in range(grid + 1):
        x = arb(2 * l) / grid - 1
        previous, current = arb(0), arb(1)
        derivative = arb(0)
        for value in derivative_coeffs:
            derivative += value * current
            previous, current = current, 2 * x * current - previous
        assert derivative > arb_fraction(F(1, 20) + derivative_lipschitz / grid)
    assert distance / (16 * (SIGMA - 1)) < F(1, 20)
    inner = 1 + sum(a * (-1) ** j for j, a in enumerate(coefficients, 1))
    outer = 1 + sum(coefficients)
    diagonal_curvature = 1 + sum(
        (1 + 16 * j * j) * a * (-1) ** j for j, a in enumerate(coefficients, 1)
    )
    assert diagonal_curvature + (1 + 1 / (SIGMA - 1)) * distance < -1
    physical_scale = (1 / (4 * arb.pi() * arb_fraction(MEAN_SQUARE))).sqrt()
    rmin = physical_scale * arb(arb_fraction(inner), arb_fraction(distance))
    rmax = physical_scale * arb(arb_fraction(outer), arb_fraction(distance))
    assert rmin > arb("0.175385829869") and rmin < arb("0.175385829871")
    assert rmax > arb("0.446852935181") and rmax < arb("0.446852935183")
    print("Physical radii at the diagonal and the axis", rmin.str(16), rmax.str(16))


def rotation_defect(data, integers, step, distance, hessian):
    """Bound below the change in the boundary equation under rigid rotation of the solid."""
    coeff = {}
    for j, a in enumerate(integers, 1):
        k = step * j
        coeff[k, 0] = F(k * a, 2 * 10**20)
        coeff[-k, 0] = -coeff[k, 0]
    # Multiplying the sine input and its field changes by i gives real Laurent coefficients.
    h = qk.rational_poly(coeff, False)
    nh = qk.rational_poly({(k, 0): k * c for (k, _), c in coeff.items()}, False)

    def project(p):
        return p.project(False) + data["K"].mid().apply_kernel(p)

    first = project(data["L1"].mid() * nh + data["B1"].mid() * h)
    dw = (
        project(
            data["Lg"].mid() * nh
            + data["Bg"].mid() * h
            - data["M"].mid() * first.conjugate()
        )
        + data["V"].mid() * h
    )
    measured = F(
        sum(
            abs(dw.coeff.get((k, 0), 0) - dw.coeff.get((-k, 0), 0))
            for k in range(2, 65, 2)
        )
        - dw.error,
        qk.UNIT,
    )
    norm, error = derivative_bounds(data, include_mean=True)
    variation = hessian * distance
    # One derivative of the certified shape correction is bounded at weight 1.
    lower = (
        measured
        - (h.upper() + nh.upper()) * (error + variation)
        - (norm + variation) * distance / (SIGMA - 1)
    )
    print("Lower bound for rigid rotation derivative", float(lower), flush=True)
    assert lower > 0
    return lower


def check_lattice_derivative(data, high_inv, high_def, low_inv, low_def, distance):
    """Prove surjectivity for all even frequencies at the exact square-lattice shape."""
    _, error = derivative_bounds(data, include_mean=True)
    inverse = max(high_inv, low_inv)
    defect = max(high_def + high_inv * error, low_def + low_inv * error)
    for residue, sine in ((0, True), (2, False), (2, True)):
        bound, mismatch = low_mode_bounds(data, residue, sine)
        inverse = max(inverse, bound)
        defect = max(defect, mismatch + bound * error)
        print(
            "Low modes",
            "sin" if sine else "cos",
            residue,
            "mod 4",
            float(bound),
            float(mismatch),
            flush=True,
        )
        assert mismatch < F(2, 10**12)
    hessian = analytic_bound(include_mean=True) * 50**2
    exact_defect = defect + hessian * inverse * distance
    print(
        "All even modes, norm and defect at the exact shape",
        float(inverse),
        float(exact_defect),
        flush=True,
    )
    assert error < F(143, 10**7) and inverse < 139
    assert defect < F(148, 1000) and exact_defect < F(21, 100)
    assert rotation_defect(data, COSINE_INTEGERS, 4, distance, hessian) > F(1, 2)


def certify(kernel):
    residual, data, symbol = fields(kernel)
    _, error = derivative_bounds(data)
    high_inv, high_def = high_mode_bounds(data, symbol)
    low_inv, low_def = low_mode_bounds(data)
    inv = max(low_inv, high_inv)
    defect = max(low_def + low_inv * error, high_def + high_inv * error)
    ball = F(1, 10**12)
    hessian = analytic_bound() * 50**2
    contraction = defect + hessian * inv**2 * ball
    print("Derivative approximation error", float(error), flush=True)
    print("Low inverse norm and defect", float(low_inv), float(low_def), flush=True)
    print("High inverse norm and defect", float(high_inv), float(high_def), flush=True)
    print(
        "Full defect, Hessian and contraction",
        float(defect),
        float(hessian),
        float(contraction),
        flush=True,
    )
    assert residual < F(806, 10**16)
    assert 256 * residual**2 < F(17, 10**25)
    assert error < F(673, 10**8) and inv < F(1622, 100)
    assert high_inv < F(1525, 100)
    assert low_def < F(2, 10**12) and high_def < F(147, 1000)
    assert defect < F(147, 1000) and hessian < 130_000_000
    assert inv * ball < F(1, 100) and contraction < F(182, 1000)
    assert contraction < 1 and residual < (1 - contraction) * ball
    distance = inv * residual / (1 - contraction)
    assert F(267, 1000) * distance < F(43, 10**14)
    # The maximizing disk ratio at these fixed phases has slope -5/6 in f.
    assert (
        residual + (4 * MEAN_SQUARE + F(5, 6)) * F(1, 10**13) < (1 - contraction) * ball
    )
    print("Scaled radius correction", float(distance), flush=True)
    check_geometry(distance)
    check_lattice_derivative(data, high_inv, high_def, low_inv, low_def, distance)
    return distance


if __name__ == "__main__":
    with arithmetic_context():
        certify(enclose_kernel())
