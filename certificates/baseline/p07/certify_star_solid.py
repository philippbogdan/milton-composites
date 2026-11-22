# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Verify the quarter-area planar inclusion for the simply connected maximizer in Problem 7."""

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
CURVE = {1: CURVE_DEN}
CURVE.update(
    {1 + 4 * t * k: n for k, n in enumerate(COSINE_INTEGERS, 1) for t in (-1, 1)}
)
DIVISOR = {}
for k, c in CURVE.items():
    if k > 0:
        for i in range(k):
            DIVISOR[i, k - 1 - i] = c
    else:
        for j in range(-k):
            DIVISOR[-1 - j, k + j] = -c


@lru_cache(None)
def weight(k):
    x = STRIP**k
    return qk.ceildiv((1 << 40) * x.numerator, x.denominator)


def strip_inverse_bound():
    """Certify a Laurent inverse for the divided difference on both complex annuli."""
    n = 1024
    samples = np.zeros((n, n))
    for (i, j), c in DIVISOR.items():
        samples[i % n, j % n] = c / CURVE_DEN
    inverse_coefficients = np.fft.fft2(1 / (np.fft.ifft2(samples) * n * n)).real / n**2
    scale = 1 << 66
    d = 156
    q = {
        (i, j): round(float(inverse_coefficients[i % n, j % n]) * scale)
        for i in range(-d, d + 1)
        for j in range(-d, d + 1)
        if (i + j) % 4 == 0
    }
    low = min(min(i, j) for i, j in DIVISOR)
    high = max(max(i, j) for i, j in DIVISOR)
    stride = high - low + 1 + 2 * d

    def pack(table, origin, last):
        enc = [0] * ((last - origin) * stride + last - origin + 1)
        for (i, j), x in table.items():
            enc[(i - origin) * stride + j - origin] = x
        return fmpz_poly(enc)

    z = (pack(DIVISOR, low, high) * pack(q, -d, d)).coeffs()
    offset = d - low
    z[offset * stride + offset] -= CURVE_DEN * scale
    ws = [weight(k) for k in range(2 * max(offset, stride) + 1)]
    err = sum(
        abs(int(val)) * ws[abs(ind // stride - offset) + abs(ind % stride - offset)]
        for ind, val in enumerate(z)
        if val
    )
    err = F(err, 2**40 * CURVE_DEN * scale)
    trial_norm = F(
        sum(abs(c) * ws[abs(i) + abs(j)] for (i, j), c in q.items()), 2**40 * scale
    )
    print(
        "Strip inverse defect and trial norm", float(err), float(trial_norm), flush=True
    )
    assert err < F(27, 1000) and trial_norm < F(773, 100)
    assert trial_norm / (1 - err) < 12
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


def enclose_kernel():
    """Enclose the bivariate Laurent series by interval sampling and an analytic tail."""
    delta, eisenstein, sup = kernel_bound()
    n = KERNEL_GRID
    period = n // 4
    gamma = {k: F(c, CURVE_DEN) for k, c in CURVE.items()}
    z = grid_values(gamma, n)
    t = grid_values({k: k * c for k, c in gamma.items()}, n)
    second = grid_values({k: k * (k - 1) * c for k, c in gamma.items()}, n)
    w = grid_values({1: F(1)}, n)
    delta_interval = scalar_interval(delta)
    series = acb_poly(
        [
            scalar_interval(eisenstein[k] - eisenstein[k - 1])
            for k in range(1, LATTICE_TERMS + 1)
        ]
    )
    # Each row is the source DFT in the variable v/w. Reflection supplies
    # the second half of the target angles.
    rows = []
    for a in range(period // 2 + 1):
        samples = []
        for b in range(n):
            l = (a + b) % n
            d = z[l] - z[a]
            p = delta_interval * d
            p2 = p * p
            p4 = p2 * p2
            reg = -delta_interval * p2 * p * series(p4) / (1 - p4)
            plane = t[l] / d - w[l] / (w[l] - w[a]) if b else second[a] / (2 * t[a])
            samples.append(plane + t[l] * reg)
        rows.append(acb.dft(samples))
    # The input coefficients are real. Rotation forces i+j divisible by four.
    # Centre every (i,j) in the N by N square before computing its weight.
    scale = arb((1, KERNEL_BITS)) / (n * period)
    data = {}
    for j in range(-n // 2, n // 2):
        col = [row[j % n] for row in rows]
        col += [x.conjugate() for x in col[-2:0:-1]]
        freq = acb.dft(col)
        for a, x in enumerate(freq):
            i = (4 * a - j + n // 2) % n - n // 2
            y = x.real * scale
            m = int(y.mid().floor().unique_fmpz())
            if abs(m) < 3:
                m = 0
            assert abs(y - m) < 5
            if m:
                data[i, j] = m << (125 - KERNEL_BITS)
    p = F(92, 100)
    assert 2 * delta.upper() * sum(map(abs, gamma.values())) < p
    tangent_norm = sum(abs(k * c) for k, c in gamma.items())
    k = LATTICE_TERMS + 1
    lattice_tail = (
        tangent_norm
        * delta.upper()
        * 24
        * p ** (4 * k - 1)
        / (4 ** (k - 2) * (1 - p**4 / 4) * (1 - p**4))
    )
    x = TAU / STRIP
    alias = 8 * sup * x ** (n // 2) * (1 + x) / (1 - x) ** 2
    # Real-sample error from the zeta tail has the same absolute bound in
    # each DFT coefficient. The sampled analytic kernel has exact symmetries.
    noise = n * n * TAU**n * (lattice_tail + F(5, 1 << KERNEL_BITS))
    error = alias + noise
    print(
        "Kernel coefficient count and Wiener error", len(data), float(error), flush=True
    )
    assert error < F(5, 10**24)
    return qk.Poly(data).inflate(error)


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


def fields(kernel):
    rad = qk.rational_poly({(k - 1, 0): F(c, CURVE_DEN) for k, c in CURVE.items()})
    tangent = qk.rational_poly({(k, 0): F(k * c, CURVE_DEN) for k, c in CURVE.items()})
    rec = inverse_trace(tangent)
    m = -tangent.conjugate() * rec

    def project(p):
        return p.project(False) + kernel.apply_kernel(p)

    g = project(m)
    w = project(m * g.conjugate())
    residual = (w - qk.scalar(TARGET)).upper()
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
            for i in range(-SYMBOL_BAND, SYMBOL_BAND + 1, 4)
        },
        weighted=False,
    )
    return residual, data, symbol


def derivative_error(data):
    """Bound the derivative error charged to all coefficient enclosures."""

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
    return out[1] + 2 * pair(data["R"])[1]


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


def source_column(k, leading, lower):
    # Twice the Laurent series of L N cos(k theta) + B cos(k theta).
    out = {}
    for p, c in leading.items():
        out[p + k] = out.get(p + k, 0) + k * c
        out[p - k] = out.get(p - k, 0) - k * c
    for p, c in lower.items():
        out[p + k] = out.get(p + k, 0) + c
        out[p - k] = out.get(p - k, 0) + c
    return {i: c for i, c in out.items() if c}


def convolve(a, b):
    if not a or not b:
        return {}

    def pack(x):
        return fmpz_poly([x.get(i, 0) for i in range(min(x), max(x) + 1)])

    offset = min(a) + min(b)
    return {offset + i: int(c) for i, c in enumerate((pack(a) * pack(b)).coeffs()) if c}


def derivative_matrix(data):
    """Form exact columns including all output rows of the finite multipliers."""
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
    top = HIGH_MODE + PADDING
    scale = 2 * DERIVATIVE_SCALE**4
    for n in range(0, top + 1, 4):
        first = project(source_column(n, d["L1"], d["B1"]))
        inside = convolve(d["M"], {-i: x for i, x in first.items()})
        for i, x in source_column(n, d["Lg"], d["Bg"]).items():
            inside[i] = inside.get(i, 0) + x * DERIVATIVE_SCALE**2
        out = project(inside)
        for i, x in source_column(n, {}, d["V"]).items():
            out[i] = out.get(i, 0) + x * DERIVATIVE_SCALE**3
        area = (d["R"].get(n, 0) + d["R"].get(-n, 0)) * (scale // DERIVATIVE_SCALE)
        column = [area] + [0] * (1 + (top + 2 * LIMIT) // 4)
        for i, x in out.items():
            assert i % 4 == 0
            column[1 + abs(i) // 4] += x
        columns.append(column)
    return columns, scale


def low_mode_bounds(data):
    """Propose padded inverse columns and verify their products with integers."""
    cols, scale = derivative_matrix(data)
    n = len(cols)
    low = 2 + HIGH_MODE // 4
    square = np.array([[x / scale for x in c[:n]] for c in cols]).T
    guess = np.linalg.solve(square, np.eye(n, low))
    b = [[round(float(x) * INVERSE_SCALE) for x in row] for row in guess]
    product = (fmpz_mat(cols).transpose() * fmpz_mat(b)).transpose().tolist()
    output_weights = [qk.WEIGHT_UNIT] + [
        qk.weight(4 * k, False) for k in range(len(product[0]) - 1)
    ]
    shape_weights = [(1 + 4 * k) * qk.weight(4 * k, False) for k in range(n)]
    inv = 0
    defect = 0
    for j, row in enumerate(product):
        row[j] -= INVERSE_SCALE * scale
        inv = max(inv, sum(abs(b[k][j]) * shape_weights[k] for k in range(n)))
        defect = max(defect, sum(abs(int(t)) * w for t, w in zip(row, output_weights)))
    return F(inv, INVERSE_SCALE * qk.WEIGHT_UNIT), F(
        defect, INVERSE_SCALE * scale * qk.WEIGHT_UNIT
    )


def analytic_bound():
    radius = F(1, 20)
    # The strip bound puts the norm of the reference divided-difference
    # inverse is < 12. Moving the radial graph by h changes D by <= sigma^2 ||h||.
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
    return (radius_norm + radius) ** 2 + MEAN_SQUARE + field**2 + TARGET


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
    inner = 1 + sum(a * (-1) ** j for j, a in enumerate(coefficients, 1))
    outer = 1 + sum(coefficients)
    physical_scale = (1 / (4 * arb.pi() * arb_fraction(MEAN_SQUARE))).sqrt()
    rmin = physical_scale * arb(arb_fraction(inner), arb_fraction(distance))
    rmax = physical_scale * arb(arb_fraction(outer), arb_fraction(distance))
    assert rmin > arb("0.175") and rmax < arb("0.447")
    print("Enclosures for minimum and maximum physical radius", rmin.str(16), rmax.str(16))


def certify(kernel):
    residual, data, symbol = fields(kernel)
    error = derivative_error(data)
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
    assert error < F(673, 10**8) and inv < F(1622, 100)
    assert high_inv < F(1525, 100)
    assert low_def < F(2, 10**12) and high_def < F(147, 1000)
    assert defect < F(147, 1000) and hessian < 130_000_000
    assert inv * ball < F(1, 100) and contraction < F(182, 1000)
    assert contraction < 1 and residual < (1 - contraction) * ball
    distance = inv * residual / (1 - contraction)
    print("Scaled radius correction", float(distance), flush=True)
    check_geometry(distance)
    return distance


if __name__ == "__main__":
    with arithmetic_context():
        assert len(COSINE_INTEGERS) == 76
        certify(enclose_kernel())
