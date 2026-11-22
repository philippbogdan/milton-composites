# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Astra's interval certificate for a four-lobed solid on the square lattice, at a general area fraction f and
core ratio r.

This is certify_fifth_star.py of Astra (../../../milton-07-clean/certify_fifth_star.py) with the fraction, the
ratio, the strip and the profile turned into arguments.  The inequalities that carry the proof are kept as
assertions; the thresholds that only recorded the numbers of the one-fifth case are replaced by printed values.
All interval arithmetic is Astra's (certify_star_solid.py, quarter_kernel.py, certify_quarter_annulus.py, copied
unchanged into this directory).

usage: certify_point.py F R STRIP profile.txt [out.json]
       F, R, STRIP are rationals written as p/q; profile.txt holds the integers 10^20 a_j of the radial profile
       radius(theta) = scale * (1 + sum_j a_j cos(4 j theta)).
environment: KERNEL_GRID (3072), KERNEL_BITS (112), SYMBOL_BAND (112), HIGH_MODE (1024), LIMIT (256), PADDING (256),
             PREC (180), CAUCHY (20,40,80,160,320,640: reciprocals of the radii tried for the Cauchy ball),
             CAP (1350), TRACE_N (2048): truncation of products in the strong norm and FFT length for 1/tangent,
             TAU_DEN (512): the strong weight is 1 + 1/TAU_DEN,
             TRIAL_N (1024): FFT length of the proposal for the inverse divided difference,
             PIN (0): PIN=1 holds the cos(4 theta) coefficient of the radius at its profile value, PIN=4,8 also the one of
             cos(8 theta) (see mode_layout_pinned)

What is proved when the script ends with "CERTIFIED":
  there is a real-analytic radial graph within `distance` (in the weighted norm, hence uniformly) of the profile,
  enclosing area exactly F in the unit cell, with W = R identically, i.e. a hole-free solid with the disk law
  (F, R); its radius lies in [rmin, rmax] with 2 rmax < 1, so the translates are disjoint; and the same holds for
  every (F', R') with |F' - F| * mean_square / F + |R' - R| <= slack."""
import sys, os, json, time
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from flint import arb

import certify_star_solid as star
import quarter_kernel as qk

t0 = time.time()
FRACTION = F(sys.argv[1]); RATIO = F(sys.argv[2]); STRIP = F(sys.argv[3])
PROFILE = sys.argv[4]
OUT = sys.argv[5] if len(sys.argv) > 5 else None
for name in ("KERNEL_GRID", "KERNEL_BITS", "SYMBOL_BAND", "HIGH_MODE", "LIMIT", "PADDING", "LATTICE_TERMS"):
    if name in os.environ:
        setattr(star, name, int(os.environ[name]))
PREC = int(os.environ.get("PREC", "180"))
RADII = [int(x) for x in os.environ.get("CAUCHY", "20,40,80,160,320,640").split(",")]
CAP = int(os.environ.get("CAP", "1350"))            # products in the strong norm drop modes beyond CAP into the error
TRACE_N = int(os.environ.get("TRACE_N", "2048"))    # FFT length of the proposal for 1 / tangent
SMALL = int(os.environ.get("SMALL_BITS", "8"))


def inverse_trace_n(p):
    """Astra's inverse_trace with the FFT length as a parameter and one more Newton step.  The proposal is checked
    exactly as there: the returned enclosure is r inflated by |r| d / (1 - d) with d = |1 - p r| < 1e-25."""
    import numpy as np
    n = TRACE_N
    c = np.zeros(n)
    for (i, _), v in p.coeff.items():
        c[i % n] += v / qk.UNIT
    proposed = np.fft.fft(1 / (np.fft.ifft(c) * n)).real / n
    # keep the proposal inside the band where its products with p stay below CAP, so that Newton's steps can correct it
    band = min(n // 2 - 1, CAP - max(abs(i) for i, _ in p.coeff) - 8)
    r = qk.Poly({(i, 0): int(float(proposed[i % n]) * qk.UNIT) for i in range(-band, band + 1) if abs(proposed[i % n]) > 1e-16})
    one = qk.scalar(1)
    for _ in range(3):
        d = one - p * r
        assert d.upper() < F(1, 1000)
        r = (r + r * d).mid()
    d = (one - p * r).upper()
    assert d < F(1, 10**25)
    return r.inflate(r.upper() * d / (1 - d))


if TRACE_N != 2048:
    star.inverse_trace = inverse_trace_n

# shape modes held at their profile values: PIN=1 means cos(4 theta); PIN=4,8 means cos(4 theta) and cos(8 theta)
_pin = os.environ.get("PIN", "0")
PINNED = [] if _pin == "0" else ([4] if _pin == "1" else [int(x) for x in _pin.split(",")])
PIN = bool(PINNED)

_mode_layout = star.mode_layout


def mode_layout_pinned(residue, sine, rectangular=False):
    """Astra's layout of one symmetry block with the pinned shape modes removed from the unknowns.

    Below the critical core ratio (PLANAR_SOLIDS.md, end of small core ratio) the linearized map of the symmetric
    block has a kernel, of dimension one where g has six zeros in the solid and two where it has ten.  Removing
    cos(4 theta), or cos(4 theta) and cos(8 theta), from the unknowns makes the approximate inverse A map into the
    shapes whose coefficients of those modes are the ones of the profile (the high-mode parametrix only produces
    modes above HIGH_MODE - SYMBOL_BAND).  The certificate is a contraction for y -> y - (H(A y) - target) in the
    residual space, with ||I - H'(0) A|| checked on every output mode as before, so it proves a solution A y of
    the two equations in that subspace."""
    inputs, outputs, scalars = _mode_layout(residue, sine, rectangular)
    if residue == 0 and not sine and not rectangular:
        inputs = [k for k in inputs if k not in PINNED]
    return inputs, outputs, scalars


if PIN:
    star.mode_layout = mode_layout_pinned

TRIAL_N = int(os.environ.get("TRIAL_N", "1024"))    # FFT length of the proposal for the inverse divided difference


def inverse_trial_n(divisor, denominator, symmetry, weight_fn=star.weight):
    """Astra's inverse_trial with the FFT length of the float proposal as a parameter (hers is 1024, which aliases
    curves of degree above 512).  Everything after the proposal is her code: the product of the divisor with the
    rounded trial inverse is formed exactly, and the returned defect and norm are those of that trial."""
    import numpy as np
    from flint import fmpz_poly
    n = TRIAL_N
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


if TRIAL_N != 1024:
    star.inverse_trial = inverse_trial_n

TAU_DEN = int(os.environ.get("TAU_DEN", "512"))     # the strong weight is tau = 1 + 1/TAU_DEN; a thinner strip needs tau below it


def log_derivative_tau(p):
    """Astra's log_derivative for a general strong weight tau: differentiating an enclosed Fourier tail from tau to
    sigma costs at most sigma / (tau - sigma) (her 513 at tau = 1 + 1/512)."""
    bound = int(star.SIGMA / (star.TAU - star.SIGMA)) + 1
    assert p.weighted and star.SIGMA / (star.TAU - star.SIGMA) < bound
    return qk.Poly({(i, j): i * c for (i, j), c in p.coeff.items()}, bound * p.error, False)


if TAU_DEN != 512:
    star.TAU = 1 + F(1, TAU_DEN)
    star.log_derivative = log_derivative_tau
res = dict(f=str(FRACTION), r=str(RATIO), strip=str(STRIP), profile=os.path.basename(PROFILE), certified=False)


@lru_cache(None)
def strip_weight(k):
    return qk.ceildiv(qk.WEIGHT_UNIT * STRIP.numerator**k, STRIP.denominator**k)


def need(cond, what):
    if not cond:
        res["failed"] = what
        raise AssertionError(what)


def radius_range(coefficients, correction):
    """rigorous bounds for the normalised radius 1 + sum a_j T_j(x), x = cos(4 theta), of every graph within
    `correction` of the profile: values on a grid, plus the Lipschitz bound sum |a_j| j^2 for d/dx.
    T_j(x) is evaluated as cos(j acos x).  (The three-term recurrence is as rigorous in ball arithmetic, but its
    enclosures widen like (1 + sqrt 2)^j and are useless for profiles of several hundred modes.)"""
    lipschitz = sum(abs(a) * j * j for j, a in enumerate(coefficients, 1))
    grid = 8192
    coef = [star.arb_fraction(a) for a in coefficients]
    lo = hi = None
    for i in range(grid + 1):
        x = arb(2 * i) / grid - 1                         # exact: a dyadic rational
        t = x.acos()
        value = arb(1)
        for j, c in enumerate(coef, 1):
            value += c * (t * j).cos()
        lo = value.lower() if lo is None else min(lo, value.lower())
        hi = value.upper() if hi is None else max(hi, value.upper())
    pad = star.arb_fraction(lipschitz / grid + correction)
    return lo - pad, hi + pad


def monotone(coefficients, correction):
    """is the radius strictly increasing from the diagonal to the axis for the exact graph?  (not needed for
    existence; reported)"""
    slope = [star.arb_fraction(j * a) for j, a in enumerate(coefficients, 1)]
    lipschitz = sum(abs(a) * j**2 * (j - 1)**2 for j, a in enumerate(coefficients, 1))
    grid = 8192
    smallest = None
    for i in range(grid + 1):
        x = arb(2 * i) / grid - 1
        old, current = arb(0), arb(1)
        derivative = arb(0)
        for value in slope:
            derivative += value * current
            old, current = current, 2 * x * current - old
        smallest = derivative.lower() if smallest is None else min(smallest, derivative.lower())
    return bool(smallest > star.arb_fraction(lipschitz / grid + correction / (16 * (star.SIGMA - 1))))


def certify():
    res.update(pin=PIN, pinned_modes=PINNED, tau_den=TAU_DEN, cap=CAP, trace_n=TRACE_N, limit=star.LIMIT, high_mode=star.HIGH_MODE, symbol_band=star.SYMBOL_BAND,
               kernel_grid=star.KERNEL_GRID, kernel_bits=star.KERNEL_BITS, prec=PREC)
    integers = [int(line) for line in Path(PROFILE).read_text().split()]
    coefficients = [F(c, 10**20) for c in integers]
    res["modes"] = len(integers)
    mean_square = 1 + sum(a * a for a in coefficients) / 2
    curve = star.curve_coefficients(integers, 4)
    # guards for settings other than Astra's (her remarks): the weights are ordered, the kernel grid carries the
    # four-fold symmetry, and no two modes of the curve fall on the same sample frequency
    need(1 < star.SIGMA < star.TAU < STRIP, "need 1 < sigma < tau < strip")
    need(star.KERNEL_GRID % 8 == 0, "the kernel grid must be divisible by 8")
    residues = [k % star.KERNEL_GRID for k in curve]
    need(len(set(residues)) == len(residues) and all(residues), "curve modes coincide modulo the kernel grid")
    need(star.HIGH_MODE - star.SYMBOL_BAND > 3 * star.LIMIT, "HIGH_MODE - SYMBOL_BAND must exceed 3 LIMIT")
    divisor = star.divided_difference(curve)
    defect, norm = star.inverse_trial(divisor, star.CURVE_DEN, 4, strip_weight)
    res["strip_defect"] = float(defect); res["strip_trial_norm"] = float(norm)
    print("Strip inverse defect and trial norm", float(defect), float(norm), flush=True)
    need(defect < 1, "strip inverse defect >= 1")
    strip_inverse = norm / (1 - defect)
    delta, eisenstein = qk.lattice_data(mean_square / (4 * FRACTION), star.LATTICE_TERMS)
    strip = STRIP
    pmax = 2 * delta.upper() * strip * (1 + sum(abs(a) * (strip**(4 * j) + strip**(-4 * j)) / 2
                                                 for j, a in enumerate(coefficients, 1)))
    res["pmax"] = float(pmax)
    print("Reference strip diameter bound", float(pmax), flush=True)
    need(pmax < 1, "strip diameter bound pmax >= 1")
    zeta_numerator = sum(abs(j * c) * strip_weight(abs(i) + abs(j)) for (i, j), c in divisor.items())
    tangent = sum(abs(k * c) * strip_weight(abs(k)) for k, c in curve.items())
    sup = (zeta_numerator * strip_inverse + 12 * tangent * delta.upper() / (1 - pmax**4)) / (2**40 * star.CURVE_DEN)
    # the lattice tail of square_profile_kernel needs 2 delta sum|gamma_k| < p for its argument p < 1
    gamma_sum = 2 * delta.upper() * sum(abs(F(c, star.CURVE_DEN)) for c in curve.values())
    p_tail = F(9, 10)
    while gamma_sum >= p_tail and p_tail < F(999, 1000):
        p_tail = (p_tail + 1) / 2
    res["p_tail"] = float(p_tail)
    kernel = star.square_profile_kernel(curve, delta, eisenstein, sup, p_tail, strip)
    res["kernel_error"] = float(F(kernel.error, qk.UNIT))
    residual, data, symbol = star.fields(kernel, curve, target=RATIO)
    _, derivative_error = star.derivative_bounds(data)
    high_norm, high_defect = star.high_mode_bounds(data, symbol)
    low_norm, low_defect = star.low_mode_bounds(data)
    inverse = max(high_norm, low_norm)
    linear_defect = max(high_defect + high_norm * derivative_error, low_defect + low_norm * derivative_error)
    res.update(residual=float(residual), derivative_error=float(derivative_error), high_norm=float(high_norm),
               high_defect=float(high_defect), low_norm=float(low_norm), low_defect=float(low_defect),
               inverse=float(inverse), linear_defect=float(linear_defect))
    print("High modes: norm %.4f defect %.4g;  low modes: norm %.4f defect %.3g;  derivative error %.3g"
          % (float(high_norm), float(high_defect), float(low_norm), float(low_defect), float(derivative_error)), flush=True)
    print("Inverse norm and full derivative defect", float(inverse), float(linear_defect), flush=True)
    need(linear_defect < 1, "linear defect >= 1")

    # Cauchy estimates for the complexified residual on a shape ball of radius rho.  Astra's driver takes
    # rho = 1/20: on the ball of radius rho/5 the second derivative is at most (2.5/rho)^2 times the supremum over
    # the ball of radius rho (Cauchy's estimate on discs of radius 4 rho/5, and the factor 2 of polarization).
    # Here rho is the best of a few values; the requirement inverse * ball < rho/5 is kept below.
    weight = lambda k: F(qk.weight(k, False), qk.WEIGHT_UNIT)
    radius_norm = 1 + sum(abs(a) * weight(4 * j) for j, a in enumerate(coefficients, 1))
    tangent_sum = sum(abs(F(k * c, star.CURVE_DEN)) * weight(abs(k)) for k, c in curve.items())
    weak_defect, weak_norm = star.inverse_trial(divisor, star.CURVE_DEN, 4, lambda k: qk.weight(k, False))
    need(weak_defect < 1, "weak inverse defect >= 1")
    weak_inverse = weak_norm / (1 - weak_defect)
    best = None
    for den in RADII:
        radius = F(1, den)
        tangent = star.SIGMA**2 * (radius + tangent_sum)
        bound = weak_inverse * star.SIGMA**2 * radius
        p = 2 * delta.upper() * star.SIGMA * (radius_norm + radius)
        if not (bound < 1 and p < 1):
            continue
        field = tangent * (weak_inverse / (1 - bound) + 12 * delta.upper() * p**3 / (1 - p**4))
        h = ((radius_norm + radius)**2 + mean_square + field**2 + RATIO) * (F(5, 2) * den)**2
        if best is None or h < best[0]:
            best = (h, radius, bound, p)
    need(best is not None, "Cauchy ball: bound or p >= 1 for every radius tried")
    hessian, radius, bound, p = best
    res.update(weak_inverse=float(weak_inverse), cauchy_radius=str(radius), cauchy_bound=float(bound), cauchy_p=float(p))
    res["hessian"] = float(hessian)
    # the ball: as large as the contraction allows, for the most slack
    gain = hessian * inverse**2
    ball = (1 - linear_defect) / (2 * gain)
    ball = F(int(ball * 10**30), 10**30)
    contraction = linear_defect + gain * ball
    res.update(ball=float(ball), contraction=float(contraction))
    print("Hessian, ball, contraction, first residual", float(hessian), float(ball), float(contraction), float(residual), flush=True)
    need(inverse * ball < radius / 5, "ball leaves the domain of the Cauchy estimate")
    need(contraction < 1, "contraction >= 1")
    need(residual < (1 - contraction) * ball, "residual too large for the ball")
    slack = (1 - contraction) * ball - residual
    res["slack"] = float(slack)
    res["f_halfwidth_at_fixed_r"] = float(slack / (mean_square / FRACTION))
    distance = residual * inverse / (1 - contraction)
    res["distance"] = float(distance)
    scale = star.scalar_interval(delta)
    lo, hi = radius_range(coefficients, distance)
    rmin = scale * lo; rmax = scale * hi
    res.update(rmin=float(rmin.lower()), rmax=float(rmax.upper()), mean_square=float(mean_square))
    print("Radius range of the exact solid in the unit cell", rmin.str(12), rmax.str(12), flush=True)
    need(bool(rmin > 0) and bool(2 * rmax < 1), "radius range does not give a solid inside the cell")
    # every solid of the parameter neighbourhood lies within inverse * ball of the profile (Astra's remark):
    # its radius range, with the lattice scale of the anchor
    family = star.arb_fraction(inverse * ball - distance)
    fmin = scale * (lo - family); fmax = scale * (hi + family)
    res.update(family_distance=float(inverse * ball), family_rmin=float(fmin.lower()), family_rmax=float(fmax.upper()))
    need(bool(fmin > 0) and bool(2 * fmax < 1), "radius range of the neighbourhood does not give solids inside the cell")
    try:
        res["monotone"] = monotone(coefficients, distance)
    except Exception:                                    # informational only
        res["monotone"] = False
    inner = 1 + sum(a * (-1)**j for j, a in enumerate(coefficients, 1))
    outer = 1 + sum(coefficients)
    err = star.arb_fraction(distance)
    res["diagonal_radius"] = (scale * arb(star.arb_fraction(inner), err)).str(14)
    res["axial_radius"] = (scale * arb(star.arb_fraction(outer), err)).str(14)
    res["certified"] = True
    print("CERTIFIED  f=%s r=%s  slack %.3g  distance %.3g" % (FRACTION, RATIO, float(slack), float(distance)), flush=True)


if __name__ == "__main__":
    try:
        star.ctx.prec  # noqa
        with star.arithmetic_context():
            if PREC != 180:
                star.ctx.prec = PREC
            if CAP != 1350 or SMALL != 8:
                qk.CAP = CAP; qk.SMALL = 1 << SMALL
            certify()
    except AssertionError as e:
        import traceback
        tb = traceback.extract_tb(e.__traceback__)[-1]
        res.setdefault("failed", "assertion at %s:%d %s: %s" % (os.path.basename(tb.filename), tb.lineno, tb.line, e))
        print("NOT CERTIFIED:", res["failed"], flush=True)
    res["seconds"] = round(time.time() - t0, 1)
    if OUT:
        json.dump(res, open(OUT, "w"), indent=1)
    print(json.dumps(res))
