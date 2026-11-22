# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""One node of an interval certificate (INTERVAL_SOLIDS.md): Astra's interval machinery for the four-lobed solid on
the square lattice, evaluated at one member p(s_j) of a polynomial family of profiles, with a prescribed approximate
inverse A(s_j).

Differences from certify_point.py, all of them bookkeeping:
  * the lattice scale delta = 1/(2 sqrt(pi b)) is the same for all nodes of an interval (b is given), the radius
    x(theta) = x_0 + sum_j x_j cos(4 j theta) is in units of delta and x_0 need not be 1;
  * the map is G(x) = (mean of x^2, Re W), with targets (4 b f, r) given per node, so the area residual is not zero
    by construction and is reported;
  * the approximate inverse can be prescribed: an integer matrix for the low block and a symbol for the high block,
    both evaluated from polynomials in the parameter (file made by iv_fit.py).  Then the reported defect and norm
    are those of the prescribed operator.  Without it the node proposes its own, as certify_point.py does, and saves
    it in floating point for the fit.
  * the crude bound M0(rho) for the complexified map on the shape ball of radius rho about the node profile is
    reported for several rho (Astra's bound: (|x|_sigma + rho)^2 + field^2).
Nothing is decided here: the inequalities of the interval theorem are checked by iv_check.py from these records.

usage: iv_node.py spec.json J out.json [own]
spec.json: {"b": "p/q", "strip": "p/q", "settings": {NAME: value}, "cauchy": [den, ...],
            "nodes": [{"s": "p/q", "area": "p/q", "ratio": "p/q", "coeffs": ["p/q", ...]}, ...],
            "inverse": "file.npz" or null, "save_inverse": true/false}
All numbers written to out.json that enter the proof are exact rationals written as strings."""
import sys, os, json, time, hashlib
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
from fractions import Fraction as F
from functools import lru_cache
from math import lcm

import numpy as np
from flint import arb, fmpz_mat, fmpz_poly

import certify_star_solid as star
import quarter_kernel as qk
import iv_family

t0 = time.time()
SPEC = json.load(open(sys.argv[1]))
JNODE = int(sys.argv[2])
OUT = sys.argv[3] % JNODE if "%" in sys.argv[3] else sys.argv[3]
SET = SPEC.get("settings", {})
for name in ("KERNEL_GRID", "KERNEL_BITS", "SYMBOL_BAND", "HIGH_MODE", "LIMIT", "PADDING", "LATTICE_TERMS"):
    if name in SET:
        setattr(star, name, int(SET[name]))
PREC = int(SET.get("PREC", 180))
CAP = int(SET.get("CAP", 1350))
TRACE_N = int(SET.get("TRACE_N", 2048))
SMALL = int(SET.get("SMALL_BITS", 8))
TRIAL_N = int(SET.get("TRIAL_N", 1024))
TAU_DEN = int(SET.get("TAU_DEN", 512))
STRIP = F(SPEC["strip"])
B = F(SPEC["b"])
RADII = [F(1, x) if isinstance(x, int) else F(x) for x in SPEC.get("cauchy", [8, 10, 12, 16, 20, 40, 80, 160])]   # radii of the crude balls
OWN = len(sys.argv) > 4 and sys.argv[4] == "own"          # propose and save this node's own inverse, whatever the spec prescribes


def fs(x):
    x = F(x)
    return "%d/%d" % (x.numerator, x.denominator)


def up(x, digits=40):
    """a rational upper bound of the nonnegative rational x with a short denominator (only to keep the records small)"""
    x = F(x)
    return F(-((-x.numerator * 10**digits) // x.denominator), 10**digits)


# ---- the three settings-dependent replacements of certify_point.py (copied; see the remarks there) -----------------
def inverse_trace_n(p):
    n = TRACE_N
    c = np.zeros(n)
    for (i, _), v in p.coeff.items():
        c[i % n] += v / qk.UNIT
    proposed = np.fft.fft(1 / (np.fft.ifft(c) * n)).real / n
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


def inverse_trial_n(divisor, denominator, symmetry, weight_fn=star.weight):
    n = TRIAL_N
    samples = np.zeros((n, n))
    for (i, j), c in divisor.items():
        samples[i % n, j % n] = c / denominator
    inverse_coefficients = np.fft.fft2(1 / (np.fft.ifft2(samples) * n * n)).real / n**2
    scale = 1 << 66
    d = 156
    q = {(i, j): round(float(inverse_coefficients[i % n, j % n]) * scale)
         for i in range(-d, d + 1) for j in range(-d, d + 1) if (i + j) % symmetry == 0}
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
    err = sum(abs(int(val)) * ws[abs(ind // stride - offset) + abs(ind % stride - offset)] for ind, val in enumerate(z) if val)
    err = F(err, 2**40 * denominator * scale)
    trial_norm = F(sum(abs(c) * ws[abs(i) + abs(j)] for (i, j), c in q.items()), 2**40 * scale)
    return err, trial_norm


def log_derivative_tau(p):
    bound = int(star.SIGMA / (star.TAU - star.SIGMA)) + 1
    assert p.weighted and star.SIGMA / (star.TAU - star.SIGMA) < bound
    return qk.Poly({(i, j): i * c for (i, j), c in p.coeff.items()}, bound * p.error, False)


if TRACE_N != 2048:
    star.inverse_trace = inverse_trace_n
star.inverse_trial = inverse_trial_n
if TAU_DEN != 512:
    star.TAU = 1 + F(1, TAU_DEN)
    star.log_derivative = log_derivative_tau


@lru_cache(None)
def strip_weight(k):
    return qk.ceildiv(qk.WEIGHT_UNIT * STRIP.numerator**k, STRIP.denominator**k)


# ---- the low block with a prescribed or a proposed inverse ---------------------------------------------------------
def low_block(data, prescribed=None):
    """Astra's low_mode_bounds.  prescribed = (integer matrix n x low, denominator) replaces the proposal.
    Returns the norm of the block of A, its defect, the layout and the proposal in floating point (or None)."""
    cols, scale = star.derivative_matrix(data)
    input_modes, output_modes, scalars = star.mode_layout(0, False)
    n = len(cols)
    low = len(scalars) + sum(k <= star.HIGH_MODE for k in output_modes)
    guess = None
    if prescribed is None:
        square = np.array([[x / scale for x in c[:n]] for c in cols]).T
        guess = np.linalg.solve(square, np.eye(n, low))
        b = [[round(float(x) * star.INVERSE_SCALE) for x in row] for row in guess]
        den = star.INVERSE_SCALE
    else:
        b, den = prescribed
        assert len(b) == n and all(len(row) == low for row in b)
    product = (fmpz_mat(cols).transpose() * fmpz_mat(b)).transpose().tolist()
    output_weights = ([qk.WEIGHT_UNIT] * len(scalars)) + [qk.weight(k, False) for k in output_modes]
    shape_weights = [(1 + k) * qk.weight(k, False) for k in input_modes]
    inv = 0
    defect = 0
    for j, row in enumerate(product):
        row[j] -= den * scale
        inv = max(inv, sum(abs(int(b[k][j])) * shape_weights[k] for k in range(n)))
        defect = max(defect, sum(abs(int(t)) * w for t, w in zip(row, output_weights)))
    return F(inv, den * qk.WEIGHT_UNIT), F(defect, den * scale * qk.WEIGHT_UNIT), (n, low), guess


def radius_range(coefficients, pad):
    """rigorous bounds for x_0 + sum x_j T_j(cos 4 theta) and every function within `pad` of it in the uniform norm"""
    lipschitz = sum(abs(a) * j * j for j, a in enumerate(coefficients[1:], 1))
    grid = 8192
    coef = [star.arb_fraction(a) for a in coefficients]
    lo = hi = None
    for i in range(grid + 1):
        x = arb(2 * i) / grid - 1
        t = x.acos()
        value = arb(0) + coef[0]
        for j, c in enumerate(coef[1:], 1):
            value += c * (t * j).cos()
        lo = value.lower() if lo is None else min(lo, value.lower())
        hi = value.upper() if hi is None else max(hi, value.upper())
    padding = star.arb_fraction(lipschitz / grid + pad)
    return lo - padding, hi + padding


def poly_eval(coefs, s):
    """sum_k coefs[k] s^k for integer arrays coefs[k] and a rational s = p/q: integer array and the denominator q^deg"""
    p, q = s.numerator, s.denominator
    deg = len(coefs) - 1
    acc = None
    for k in range(deg, -1, -1):                          # Horner on numerators: value * q^deg
        term = coefs[k] * (q ** (deg - k))
        acc = term if acc is None else acc * p + term
    return acc, q ** deg


def poly_eval2(coefs, exponent, degs, sigma):
    """sum_{k1,k2} coefs[k1 (d2+1) + k2] s1^k1 s2^k2 / 2^exponent for int64 arrays coefs[...] and rationals s1, s2:
    integer (object) array and its denominator"""
    d1, d2 = int(degs[0]), int(degs[1])
    (p1, q1), (p2, q2) = [(s.numerator, s.denominator) for s in sigma]
    acc = None
    for k1 in range(d1 + 1):
        for k2 in range(d2 + 1):
            w = p1 ** k1 * q1 ** (d1 - k1) * p2 ** k2 * q2 ** (d2 - k2)
            term = coefs[k1 * (d2 + 1) + k2].astype(object) * w
            acc = term if acc is None else acc + term
    return acc, (1 << exponent) * q1 ** d1 * q2 ** d2


def main():
    if "family2" in SPEC:                                  # a patch: node J = (j1, j2) of the tensor grid
        g = SPEC["grid"]
        j1, j2 = divmod(JNODE, len(g["sigma2"]))
        s1, s2 = F(g["sigma1"][j1]), F(g["sigma2"][j2])
        area_t, ratio_t = iv_family.targets2(SPEC["family2"], SPEC["b"], s1, s2)
        nd = dict(s="%s,%s" % (g["sigma1"][j1], g["sigma2"][j2]), area=fs(area_t), ratio=fs(ratio_t), sigma2d=(s1, s2),
                  coeffs=iv_family.rounded(iv_family.family2(SPEC["family2"], s1, s2)))
    else:
        nd = SPEC["nodes"][JNODE]
    res = dict(node=JNODE, s=nd["s"], area=nd["area"], ratio=nd["ratio"], b=SPEC["b"], strip=SPEC["strip"], settings=SET,
               limit=star.LIMIT, high_mode=star.HIGH_MODE, symbol_band=star.SYMBOL_BAND, padding=star.PADDING,
               kernel_grid=star.KERNEL_GRID, done=False)
    x = [F(c) for c in nd["coeffs"]]                       # x_0, x_1, ...: radius = x_0 + sum_j x_j cos(4 j theta)
    res["profile_sha"] = iv_family.profile_sha(x)          # the checker recomputes this from the family
    den = 2 * lcm(*[c.denominator for c in x])
    star.CURVE_DEN = den
    curve = {1: int(x[0] * den)}
    for j, c in enumerate(x[1:], 1):
        if c:
            curve[1 + 4 * j] = curve[1 - 4 * j] = int(c * den / 2)
    assert all(F(v, den) == (x[0] if k == 1 else x[abs(k - 1) // 4] / 2) for k, v in curve.items())
    mean_square = x[0] ** 2 + sum(c * c for c in x[1:]) / 2
    area_target = F(nd["area"]); ratio = F(nd["ratio"])
    area_residual = abs(mean_square - area_target)
    res.update(modes=len(x) - 1, mean_square=fs(mean_square), area_residual=fs(area_residual))
    assert 1 < star.SIGMA < star.TAU < STRIP
    assert star.KERNEL_GRID % 8 == 0
    residues = [k % star.KERNEL_GRID for k in curve]
    assert len(set(residues)) == len(residues) and all(residues)
    assert star.HIGH_MODE - star.SYMBOL_BAND > 3 * star.LIMIT
    divisor = star.divided_difference(curve)
    defect, norm = star.inverse_trial(divisor, den, 4, strip_weight)
    assert defect < 1, "strip inverse defect >= 1"
    strip_inverse = norm / (1 - defect)
    delta, eisenstein = qk.lattice_data(B, star.LATTICE_TERMS)
    strip = STRIP
    pmax = 2 * delta.upper() * strip * (abs(x[0]) + sum(abs(a) * (strip ** (4 * j) + strip ** (-4 * j)) / 2 for j, a in enumerate(x[1:], 1)))
    assert pmax < 1, "strip diameter bound pmax >= 1"
    zeta_numerator = sum(abs(j * c) * strip_weight(abs(i) + abs(j)) for (i, j), c in divisor.items())
    tangent = sum(abs(k * c) * strip_weight(abs(k)) for k, c in curve.items())
    sup = (zeta_numerator * strip_inverse + 12 * tangent * delta.upper() / (1 - pmax ** 4)) / (2 ** 40 * den)
    gamma_sum = 2 * delta.upper() * sum(abs(F(c, den)) for c in curve.values())
    p_tail = F(9, 10)
    while gamma_sum >= p_tail and p_tail < F(999, 1000):
        p_tail = (p_tail + 1) / 2
    kernel = star.square_profile_kernel(curve, delta, eisenstein, sup, p_tail, strip)
    res.update(strip_defect=float(defect), pmax=float(pmax), kernel_error=float(F(kernel.error, qk.UNIT)))
    residual, data, symbol = star.fields(kernel, curve, target=ratio)
    res["w_residual"] = fs(up(residual))
    res["residual"] = fs(up(residual + area_residual))
    _, derivative_error = star.derivative_bounds(data)
    res["derivative_error"] = fs(up(derivative_error))
    print("node %d  s=%s  residual %.3e (area part %.3e)  derivative error %.3e  [%.0f s]"
          % (JNODE, nd["s"], float(residual + area_residual), float(area_residual), float(derivative_error), time.time() - t0), flush=True)

    # ---- the approximate inverse ------------------------------------------------------------------------------------
    inv_file = None if OWN else SPEC.get("inverse")
    if inv_file and "family2" in SPEC:
        z = np.load(inv_file)
        b, bden = poly_eval2(z["low"], int(z["low_exp"]), z["degs"], nd["sigma2d"])
        b = [[int(v) for v in row] for row in b]
        sv, sden = poly_eval2(z["symbol"], int(z["symbol_exp"]), z["degs"], nd["sigma2d"])
        band = int(z["band"])
        assert band == star.SYMBOL_BAND and len(sv) == 2 * (band // 4) + 1
        symbol_used = qk.rational_poly({(i, 0): F(int(v), sden) for i, v in zip(range(-band, band + 1, 4), sv) if v}, weighted=False)
        low_norm, low_defect, shape, _ = low_block(data, (b, bden))
        res["inverse_file"] = os.path.basename(inv_file)
        res["inverse_sha"] = hashlib.sha256(open(inv_file, "rb").read()).hexdigest()
    elif inv_file:
        z = np.load(inv_file, allow_pickle=True)
        s = F(nd["sigma"])                                 # the normalised parameter in which the polynomials are written
        low_coefs = list(z["low"])                         # integer (object) arrays n x low, one per power of sigma
        b, bden = poly_eval(low_coefs, s)
        bden *= int(z["low_den"])
        b = [[int(v) for v in row] for row in b]
        sym_coefs = list(z["symbol"])                      # integer (object) arrays of length 2 band/4 + 1
        sv, sden = poly_eval(sym_coefs, s)
        sden *= int(z["symbol_den"])
        band = int(z["band"])
        assert band == star.SYMBOL_BAND and len(sv) == 2 * (band // 4) + 1
        symbol_used = qk.rational_poly({(i, 0): F(int(v), sden) for i, v in zip(range(-band, band + 1, 4), sv) if v}, weighted=False)
        low_norm, low_defect, shape, _ = low_block(data, (b, bden))
        res["inverse_file"] = os.path.basename(inv_file)
        res["inverse_sha"] = hashlib.sha256(open(inv_file, "rb").read()).hexdigest()
    else:
        low_norm, low_defect, shape, guess = low_block(data)
        symbol_used = symbol
        if OWN or SPEC.get("save_inverse"):
            sym = np.array([float(F(symbol.coeff.get((i, 0), 0), qk.UNIT)) for i in range(-star.SYMBOL_BAND, star.SYMBOL_BAND + 1, 4)])
            np.savez_compressed(OUT.replace(".json", "_inv.npz"), low=guess, symbol=sym, band=star.SYMBOL_BAND)
    high_norm, high_defect = star.high_mode_bounds(data, symbol_used)
    inverse = max(high_norm, low_norm)
    linear_defect = max(high_defect + high_norm * derivative_error, low_defect + low_norm * derivative_error)
    res.update(shape=list(shape), low_norm=fs(up(low_norm)), low_defect=fs(up(low_defect)), high_norm=fs(up(high_norm)),
               high_defect=fs(up(high_defect)), inverse=fs(up(inverse)), linear_defect=fs(up(linear_defect)))
    print("   low: norm %.4f defect %.3e   high: norm %.4f defect %.4f   A: norm %.4f defect %.4f  [%.0f s]"
          % (float(low_norm), float(low_defect), float(high_norm), float(high_defect), float(inverse), float(linear_defect), time.time() - t0), flush=True)

    # ---- crude bounds on complex shape balls about this profile (Astra's estimate) ----------------------------------
    weight = lambda k: F(qk.weight(k, False), qk.WEIGHT_UNIT)
    radius_norm = abs(x[0]) + sum(abs(a) * weight(4 * j) for j, a in enumerate(x[1:], 1))
    tangent_sum = sum(abs(F(k * c, den)) * weight(abs(k)) for k, c in curve.items())
    weak_defect, weak_norm = star.inverse_trial(divisor, den, 4, lambda k: qk.weight(k, False))
    assert weak_defect < 1, "weak inverse defect >= 1"
    weak_inverse = weak_norm / (1 - weak_defect)
    balls = []
    for radius in RADII:
        tan = star.SIGMA ** 2 * (radius + tangent_sum)
        bound = weak_inverse * star.SIGMA ** 2 * radius
        p = 2 * delta.upper() * star.SIGMA * (radius_norm + radius)
        if not (bound < 1 and p < 1):
            continue
        field = tan * (weak_inverse / (1 - bound) + 12 * delta.upper() * p ** 3 / (1 - p ** 4))
        m0 = (radius_norm + radius) ** 2 + field ** 2
        balls.append(dict(radius=fs(radius), m0=fs(up(m0)), p=float(p), bound=float(bound)))
    res.update(radius_norm=fs(up(radius_norm)), tangent_sum=fs(up(tangent_sum)), weak_inverse=fs(up(weak_inverse)), balls=balls)
    scale = star.scalar_interval(delta)
    lo, hi = radius_range(x, F(0))
    res.update(delta_upper=fs(up(delta.upper())), x_min=fs(F(int((lo * 10**30).floor().unique_fmpz()), 10**30)),
               x_max=fs(F(int((hi * 10**30).ceil().unique_fmpz()), 10**30)),
               rmin=float((scale * lo).lower()), rmax=float((scale * hi).upper()))
    res["done"] = True
    print("   balls: %s   radius in the cell [%.6f, %.6f]" % ("  ".join("%s: %.3g" % (b["radius"], float(F(b["m0"]))) for b in balls),
                                                              res["rmin"], res["rmax"]), flush=True)
    return res


if __name__ == "__main__":
    res = dict(node=JNODE, done=False)
    try:
        with star.arithmetic_context():
            if PREC != 180:
                star.ctx.prec = PREC
            if CAP != 1350 or SMALL != 8:
                qk.CAP = CAP; qk.SMALL = 1 << SMALL
            res = main()
    except AssertionError as e:
        import traceback
        tb = traceback.extract_tb(e.__traceback__)[-1]
        res["failed"] = "assertion at %s:%d %s: %s" % (os.path.basename(tb.filename), tb.lineno, tb.line, e)
        print("NODE FAILED:", res["failed"], flush=True)
    res["seconds"] = round(time.time() - t0, 1)
    tmp = "%s.tmp%d" % (OUT, os.getpid())                   # write then rename, so that a record is never seen half written
    with open(tmp, "w") as fh:
        json.dump(res, fh, indent=1)
    os.replace(tmp, OUT)
