"""Exact checks for SOLUTION.md. Run with python verify.py (requires SymPy)."""

from math import comb

import sympy as sp


Q = sp.Rational
ROOT = sp.sqrt(10)
LAM = Q(9, 10)
B = ROOT / 3
BUDGET = Q(1, 4)
ARITHMETIC = Q(11, 2)
HARMONIC = Q(20, 11)
SHEAR_LOW, SHEAR_HIGH = map(Q, ("0.53163717318", "0.53163717320"))


def sign(value):
    """Sign in Q(sqrt(10)), using rational comparisons only."""
    value = sp.expand(value)
    rational = value.coeff(ROOT, 0)
    radical = value.coeff(ROOT)
    assert rational.is_Rational and radical.is_Rational
    assert sp.expand(value - rational - radical * ROOT) == 0
    if rational == 0 or radical == 0 or rational * radical > 0:
        return sp.sign(rational + radical)
    return sp.sign(rational) * sp.sign(rational**2 - 10 * radical**2)


def endpoint(r):
    tau = 2 * r - 1 / r**2
    u = 11 * r - 10 / r**2
    d = (u + tau) / 2 - B
    hard_norm = 2 * r**2 + 1 / r**4
    energy = 1 / B - B * d - Q(3, 2) + (u**2 + tau**2) / 4
    energy += Q(9, 4) * (hard_norm - 3)
    shear_squared = (d**2 - (B - LAM) ** 2) / LAM**2
    return energy, shear_squared


def check_endpoint():
    # Check the stationary substitution and derivative before isolating the root.
    r = sp.symbols("r", positive=True)
    tau = 2 * r - 1 / r**2
    u = 11 * r - 10 / r**2
    d = (tau + u) / 2 - B
    hard_penalty = Q(9, 2) * (r**2 + 2 / r - 3) + Q(9, 20) * (u - r) ** 2
    dual = 1 / B - B * d + u * (B + d) - (3 + u**2) / 2 + hard_penalty / 2
    energy, _ = endpoint(r)
    assert sp.simplify(dual - energy) == 0
    assert sp.simplify(energy.diff(r) - (u - B) * d.diff(r)) == 0

    r_low, r_high = map(Q, ("1.03278619490856271", "1.03278619490856273"))
    assert 1 < r_low < r_high and sign(B - r_high) > 0
    assert sign(u.subs(r, r_low) - B) > 0
    assert sign(d.subs(r, r_low)) > 0
    e_low, g2_low = endpoint(r_low)
    e_high, g2_high = endpoint(r_high)
    assert sign(BUDGET - e_low) > 0 and sign(e_high - BUDGET) > 0
    assert sign(g2_low - SHEAR_LOW**2) > 0 and sign(SHEAR_HIGH**2 - g2_high) > 0
    print("Certified 1.03278619490856271 < r* < 1.03278619490856273")
    print("Certified 0.53163717318 < mixed supremum < 0.53163717320")


def check_two_level_split():
    b, x, z, r, t = sp.symbols("b x z r t", positive=True)
    c = r + 1 / r**2
    # Determinant of the 2,3 block of J - K, with e = (0, sqrt(t), sqrt(1-t)).
    minor = (b - r + c * t) * (1 / r**2 - z - c * t) - c**2 * t * (1 - t)
    tilt = (b - r) * (1 / r**2 - z) / (c * (b + z))
    assert sp.factor(minor.subs(t, tilt)) == 0
    # Unit Rayleigh quotient for T = diag(x/r, r/x).
    v1_squared = r / (x + r)
    assert sp.factor(x / r * v1_squared + r / x * (1 - v1_squared) - 1) == 0


def check_bernstein_bound(energy, parameter, degree, label):
    power = sp.Poly(energy, parameter)
    assert power.degree() == degree
    coeffs = [
        sum(power.nth(i) * Q(comb(j, i), comb(degree, i)) for i in range(j + 1))
        for j in range(degree + 1)
    ]
    assert all(sign(BUDGET - value) > 0 for value in coeffs)
    print(label, [float(c) for c in coeffs])
    return coeffs


def check_tilted_path(stretch, shear, normal_z, scale):
    t = sp.symbols("t", real=True)
    normal = sp.Matrix([1, 0, normal_z])
    tangent = sp.Matrix([normal_z, 0, -1])
    assert normal.dot(tangent) == 0
    jump = scale * tangent * normal.T
    lateral = 1 / sp.sqrt(stretch)
    mean = sp.diag(lateral, lateral, stretch)
    mean[0, 2] = t * shear * stretch
    soft = mean * (sp.eye(3) + t * jump)
    hard = mean * (sp.eye(3) - t * jump)
    assert sp.simplify(soft.det()) == sp.simplify(hard.det()) == 1
    energy = (sum(a**2 for a in soft) + 10 * sum(a**2 for a in hard) - 33) / 4
    check_bernstein_bound(energy, t, 4, f"Single stack at stretch {stretch}")


def check_synchronous_path():
    t = sp.symbols("t", real=True)
    mean = sp.diag(B, B, LAM)
    mean[0, 2] = t * Q(53_163_717, 100_000_000) * LAM
    inner_fraction = Q(252_483, 1_000_000)
    outer_fraction = 1 - 1 / (2 * (1 - inner_fraction))
    assert 0 < outer_fraction < 1 and (1 - outer_fraction) * (1 - inner_fraction) == Q(1, 2)

    def split(parent, fraction, normal_components, tangent_xy):
        normal = sp.Matrix(normal_components)
        v1, v2 = (Q(v, 10**14) for v in tangent_xy)
        tangent = sp.Matrix([v1, v2, -(normal[0] * v1 + normal[1] * v2) / normal[2]])
        assert normal.dot(tangent) == 0
        jump = t * tangent * normal.T
        return parent * (sp.eye(3) + (1 - fraction) * jump), parent * (sp.eye(3) - fraction * jump)

    outer_soft, core = split(
        mean, outer_fraction, (138_297, -233_434, 1_000_000), (61_576_076, -13_220_643)
    )
    inner_soft, hard = split(
        core, inner_fraction, (138_382, 228_323, 1_000_000), (80_885_215, 17_694_550)
    )
    energy = 0
    for weight, modulus, matrix in [
        (outer_fraction, 1, outer_soft),
        ((1 - outer_fraction) * inner_fraction, 1, inner_soft),
        (Q(1, 2), 10, hard),
    ]:
        energy += weight * modulus * (sum(a**2 for a in matrix) - 3) / 2
    coefficients = check_bernstein_bound(energy, t, 6, "Two-level path to shear 0.53163717")
    assert all(sign(coefficients[-1] - value) > 0 for value in coefficients[:-1])
    assert sign(coefficients[-1] - Q("0.2499999974")) > 0
    assert sign(Q("0.2499999976") - coefficients[-1]) > 0


def check_pure_and_horizontal():
    pure_squared = 2 * BUDGET / HARMONIC
    assert pure_squared == Q(11, 40) and HARMONIC**2 * pure_squared < 1
    comp = ARITHMETIC * (2 / LAM + LAM**2 - 3) / 2
    shear = Q(1, 2)
    pure = HARMONIC * shear**2 / 2
    mixed = comp + LAM**2 * pure
    assert comp == Q(319, 3600) and comp < BUDGET and pure < BUDGET < mixed

    # F_hard.T * F_hard - eta * I is positive definite up to this shear.
    eta = Q(9, 10) * LAM**2
    off_diagonal = HARMONIC * LAM * shear / 10
    assert B**2 > eta
    assert (B**2 - eta) * (LAM**2 - eta) - eta * off_diagonal**2 > 0
    horiz_squared = 2 * (BUDGET - comp) / (HARMONIC * LAM**2)
    assert Q("0.46815605947") ** 2 < horiz_squared < Q("0.46815605948") ** 2
    print("Pure shear ceiling", float(sp.sqrt(pure_squared)))
    print("Horizontal mixed ceiling", float(sp.sqrt(horiz_squared)))
    print("Horizontal compression, pure shear, combined", *map(float, (comp, pure, mixed)))


def check_additive_comparison():
    r_low, r_high = map(Q, ("1.01203060000826452", "1.01203060000826453"))

    def compression_equation(r):
        return 13 * r - 11 / r**2 - 4 * B + 2 * LAM

    assert sign(compression_equation(r_low)) < 0 < sign(compression_equation(r_high))
    assert 1 < r_low < r_high and sign(B - r_high) > 0
    assert sign(11 * r_low - 10 / r_low**2 - B) > 0  # L increases across the bracket.
    energy_low, energy_high = map(Q, ("0.03282075553", "0.03282075555"))
    assert sign(endpoint(r_low)[0] - energy_low) > 0
    assert sign(energy_high - endpoint(r_high)[0]) > 0
    assert HARMONIC * LAM * SHEAR_HIGH < 1
    added_low = energy_low + HARMONIC * (LAM * SHEAR_LOW) ** 2 / 2
    added_high = energy_high + HARMONIC * (LAM * SHEAR_HIGH) ** 2 / 2
    assert Q("0.2409451627") < added_low < added_high < Q("0.2409451629")
    assert Q("0.0090548371") < BUDGET - added_high < BUDGET - added_low < Q("0.0090548373")
    denom = HARMONIC * LAM**2
    assert Q("0.543078977") ** 2 < 2 * (BUDGET - energy_high) / denom
    assert 2 * (BUDGET - energy_low) / denom < Q("0.543078979") ** 2
    print("Certified 0.03282075553 < pure compression endpoint infimum < 0.03282075555")
    print("Certified 0.0090548371 < mixed cost minus separate endpoint costs < 0.0090548373")


def check_stack_calibration():
    b, d, s, sigma, spread = sp.symbols("b d s sigma P", positive=True)
    a = b - 1 / b**2
    beta = ARITHMETIC * a / d
    q = HARMONIC * d
    A, C = q + beta * b, b + beta * q
    U = b + q

    def g(k, stretch):
        return (k * (stretch**2 + 2 / stretch - 3) / 2
                - (A - beta * stretch) ** 2 / (2 * k) - C * stretch - 1 / stretch)

    for k in (1, 10):
        assert sp.factor(sp.diff(g(k, s), s).subs(s, b)) == 0
        assert sp.factor(sp.diff(g(k, s), s, 2) - k + beta**2 / k - 2 * (k - 1) / s**3) == 0

    soft_negative = sigma**2 / 2 - Q(3, 2) + C * sigma - (A + beta * sigma) ** 2 / 2
    assert sp.factor(soft_negative - g(1, b) - (1 - beta**2) * (sigma + b) ** 2 / 2) == 0
    ell = spread * (A + beta * sigma) - C * sigma - 1 / sigma
    # On diag(l, -sigma, n), with l - n = P and ln = -1/sigma.
    reflection = U * (spread - sigma) + sigma * spread - 1 / sigma
    assert sp.factor(ell - reflection + (1 - beta) * (spread * (sigma + b) - q * sigma)) == 0
    penalty = Q(9, 2) * (s**2 + 2 / s - 3) + Q(9, 20) * (U - s) ** 2
    assert sp.factor(g(10, b) - penalty.subs(s, b) + (3 + U**2) / 2 - (1 - beta) * q * b) == 0
    assert sp.factor(penalty.diff(s).subs(s, b) + Q(9, 10) * q * (1 - beta)) == 0

    mean_ell = q * d + C * b + 1 / b
    optimal = ARITHMETIC * (b**2 + 2 / b - 3) / 2 + HARMONIC * d**2 / 2
    assert sp.factor(mean_ell + (g(1, b) + g(10, b)) / 2 - optimal) == 0


def check_mild_compression_path():
    b = sp.symbols("b", positive=True)
    c = b**2 + 2 / b - 3
    a = b - 1 / b**2
    switch = ARITHMETIC * c / 2 + HARMONIC * (ARITHMETIC * a)**2 / 2 - BUDGET
    b_low, b_high = Q("1.03224027994"), Q("1.03224027995")
    assert switch.subs(b, b_low) < 0 < switch.subs(b, b_high)
    assert Q("0.9385089009") < 1 / b_high**2 < 1 / b_low**2 < Q("0.9385089011")
    cap = Q("1.033")
    assert b_high < cap and c.subs(b, cap) < Q(".00331") and a.subs(b, cap) < Q(".097")
    assert ARITHMETIC * (2 * cap**2 + cap**-4 - 3) / 2 < BUDGET
    offset_sq = (2 * BUDGET - ARITHMETIC * c) / HARMONIC - a**2
    assert offset_sq.subs(b, cap) > Q(1, 4)
    assert 2 * BUDGET / HARMONIC < Q(".525")**2
    assert cap**2 - 1 / cap < Q(".10") and 1 / cap > Q(".96")
    assert 9 * Q(".10") - 6 * Q(".50") + 1 + Q(".525")**2 - Q(".96") < 0
    assert 4 * (ARITHMETIC - HARMONIC) / 10 < HARMONIC

    gamma_sq = sp.expand(b**4 * offset_sq)
    peak_cubic = 483 * b**3 - 748 * b + 243
    assert sp.factor(sp.diff(gamma_sq, b) + b**2 * peak_cubic / 20) == 0
    lo, hi = Q("1.02955979376733"), Q("1.02955979376734")
    assert 1 < lo < hi < b_low and peak_cubic.subs(b, lo) < 0 < peak_cubic.subs(b, hi)
    assert Q(".9434021280") < 1 / hi**2 < 1 / lo**2 < Q(".9434021281")
    lower = -161 * hi**6 / 40 + 187 * lo**4 / 20 - 81 * hi**3 / 20 - 1
    upper = -161 * lo**6 / 40 + 187 * hi**4 / 20 - 81 * lo**3 / 20 - 1
    assert Q(".5402837964")**2 < lower < upper < Q(".5402837965")**2
    print("Certified mild-branch peak shear in (0.5402837964, 0.5402837965)")
    print("Certified peak stretch in (0.9434021280, 0.9434021281)")


if __name__ == "__main__":
    check_endpoint()
    check_two_level_split()
    check_tilted_path(LAM, Q(5277, 10000), 6, Q(227, 20000))
    check_tilted_path(Q(32, 33) ** 2, Q(27, 50), 11, Q(7, 2000))
    check_synchronous_path()
    check_pure_and_horizontal()
    check_additive_comparison()
    check_stack_calibration()
    check_mild_compression_path()
