"""Rigorous Fourier certificate for the explicit annulus in ALGEBRAIC_ANNULI.md."""

from fractions import Fraction as F
from math import comb


# The two physical radii are delta times the Fourier radii below.
A = F("0.67741901015367")
RATIO = F(15, 32)
OUTER = [84529618641662, 3225706385536, 221445533238, 17869588419,
         1557990071, 142454352, 13467392, 1305838, 129183, 12989, 1323, 133]
INNER = [142425096111586, 6134846771104, 368761352759, 25803008992,
         1969713957, 159090837, 13367960, 1156626, 102353, 9221, 843, 78]

# Real coefficients in units of 10^-18 of the four trial-potential series.
H_POS = [-45783801830283910, -1361826378768232, -40384466297505,
         -1616819994665, -76316694048, -3947525876, -213956936, -11922643,
         -677167, -39042, -2392, 42, 1050, -264, -82, 15]
H_NEG = [-677569010970715535, -14290708722359852, -1297061777746076,
         -163607702996667, -23962477044631, -3823410061215, -644921014300,
         -113109502787, -20419025400, -3769078632, -708125428, -134965780,
         -26028213, -5059173, -968095, -151872]
C_EXT = [6422675303578105, 445690554163413, 42959861119572, 4711033619775,
         557848921505, 69577132093, 9007775889, 1199283018, 163176809,
         22590128, 3171770, 449993, 63086, 8805, 1202, 144]
D_EXT = [42006123178159251, 2343964291596658, 181742166599557,
         17583705298981, 1937116279362, 231024435133, 29024734495,
         3782151247, 506350909, 69218677, 9620640, 1355010, 192178, 27297,
         3838, 489]

UNIT = 1 << 600
DEGREE = 192
LATTICE_TERMS = 64


def ceildiv(n, d):
    return -((-n) // d)


class Series:
    """Laurent polynomial plus a ball in sum_k (1+|k|)|a_k|, in dyadic units."""

    def __init__(self, coeff, error=0):
        self.coeff = {k: x for k, x in coeff.items() if x}
        self.error = error
        self.size = sum((1 + abs(k)) * abs(x) for k, x in self.coeff.items())

    def upper(self):
        return F(self.size + self.error, UNIT)

    def value_bound(self):
        return F(sum(map(abs, self.coeff.values())) + self.error, UNIT)

    def __add__(self, other):
        coeff = self.coeff.copy()
        for k, x in other.coeff.items():
            coeff[k] = coeff.get(k, 0) + x
        return Series(coeff, self.error + other.error)

    def __neg__(self):
        return Series({k: -x for k, x in self.coeff.items()}, self.error)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        coeff = {}
        for i, x in self.coeff.items():
            for j, y in other.coeff.items():
                k = i + j
                coeff[k] = coeff.get(k, 0) + x * y
        # The three products involving an input error use submultiplicativity.
        error = self.error * (other.size + other.error) + self.size * other.error
        rounded = {}
        for k, x in coeff.items():
            y = (x + UNIT // 2) // UNIT if abs(k) <= DEGREE else 0
            rounded[k] = y
            error += (1 + abs(k)) * abs(x - UNIT * y)
        return Series(rounded, ceildiv(error, UNIT))

    def scaled(self, scalar):
        return self * enclose(scalar)

    def shifted(self, n):
        error = (1 + abs(n)) * self.error
        coeff = {}
        for k, x in self.coeff.items():
            if abs(k + n) <= DEGREE:
                coeff[k + n] = x
            else:
                error += (1 + abs(k + n)) * abs(x)
        return Series(coeff, error)

    def conjugated(self):
        return Series({-k: x for k, x in self.coeff.items()}, self.error)


def enclose(lo, hi=None):
    if hi is None:
        hi = lo
    lower = (UNIT * lo) // 1
    upper = -((-UNIT * hi) // 1)
    mid = (lower + upper) // 2
    return Series({0: mid}, upper - mid)


ZERO = enclose(0)
ONE = enclose(1)


def decimal_bounds(lo, hi):
    scale = 10**48
    return F((lo * scale) // 1, scale), F(-((-hi * scale) // 1), scale)


def pi_bounds():
    # Machin's formula and the alternating-series remainder.
    def atan_inverse(k):
        terms = [F((-1)**j, (2*j + 1) * k**(2*j + 1)) for j in range(40)]
        partial = sum(terms)
        return partial, partial + F(1, 81 * k**81)

    a, b = atan_inverse(5)
    c, d = atan_inverse(239)
    return decimal_bounds(16*a - 4*d, 16*b - 4*c)


def positive_exp_bounds(x):
    assert 0 < x < 7
    term = total = F(1)
    for j in range(1, 81):
        term *= x / j
        total += term
    return total, total + 2 * term * x / 81


def lattice_g4(pi_lo, pi_hi):
    q_lo, q_hi = decimal_bounds(1 / positive_exp_bounds(2*pi_hi)[1],
                                1 / positive_exp_bounds(2*pi_lo)[0])
    assert 0 < q_lo <= q_hi < F(1, 100)

    def row(n, q):
        return n**3 * q**n / (1 - q**n)

    lower = sum(row(n, q_lo) for n in range(1, 17))
    upper = sum(row(n, q_hi) for n in range(1, 17)) + 2 * row(17, q_hi)
    return enclose(pi_lo**4 * (1 + 240*lower) / 45,
                   pi_hi**4 * (1 + 240*upper) / 45)


def lattice_series(b):
    pi_lo, pi_hi = pi_bounds()
    delta4 = enclose(1 / (16 * pi_hi**2 * b**2), 1 / (16 * pi_lo**2 * b**2))
    assert F(delta4.coeff[0] - delta4.error, UNIT) > F(3, 8)**4
    assert delta4.upper() < F(39, 100)**4
    c = [ZERO, lattice_g4(pi_lo, pi_hi).scaled(3)]
    for j in range(2, LATTICE_TERMS + 1):
        products = sum((c[k] * c[j-k] for k in range(1, j)), ZERO)
        c.append(products.scaled(F(6, (4*j-2)*(4*j-3)-12)))
    result = []
    power = ONE
    for j in range(1, LATTICE_TERMS + 1):
        power = power * delta4
        result.append((c[j] * power).scaled(F(1, 4*j-1)))
    return result


def radial_series(mean, cosines):
    radius = enclose(mean)
    for j, amplitude in enumerate(cosines, 1):
        half = enclose(amplitude / 2)
        radius = radius + half.shifted(4*j) + half.shifted(-4*j)
    return radius


def inverse_radius(radius, mean):
    # Any approximate inverse is allowed. The final geometric series proves
    # the enclosure for the reciprocal of the actual input radius.
    trial = enclose(1 / mean)
    for _ in range(6):
        product = trial * (enclose(2) - radius * trial)
        trial = Series(product.coeff)
    defect = (ONE - radius * trial).upper()
    assert defect < 1
    error = trial.size * defect / (1 - defect)
    return Series(trial.coeff, -((-error) // 1))


def curve_powers(radius, mean, first, last):
    result = {0: ONE}
    for step, base, count in [(1, radius, last), (-1, inverse_radius(radius, mean), -first)]:
        power = ONE
        for j in range(1, count + 1):
            power = power * base
            result[step*j] = power.shifted(step*j)
    return result


def periodic_weights(poles, lattice):
    weights = {-k: enclose(v) for k, v in poles.items()}
    for j, g in enumerate(lattice, 1):
        for k, value in poles.items():
            if 4*j >= k:
                n = 4*j - k
                weights[n] = weights.get(n, ZERO) - g.scaled(value * comb(4*j-1, k-1))
    return weights


def evaluate(weights, powers):
    return sum((v * powers[k] for k, v in weights.items()), ZERO)


def main():
    if not __debug__:
        raise RuntimeError("Use ordinary Python execution to enable all certificate checks.")
    u = [F(n, 10**16) for n in OUTER]
    v = [F(n, 10**16) for n in INNER]
    b = 1 - A**2 + sum(x*x-y*y for x, y in zip(u, v)) / 2
    outer, inner = radial_series(F(1), u), radial_series(A, v)
    assert outer.upper() < F(21, 20)
    assert A - sum(map(abs, v)) > F(3, 5)
    assert 1 - A - sum(abs(x-y) for x, y in zip(u, v)) > F(1, 4)
    for coeff in (u, v):
        assert sum(4*j*abs(c) for j, c in enumerate(coeff, 1)) < F(1, 10)
    # Margins in physical coordinates for the compact degree-48 class.
    assert F(3, 8) * (A - sum(map(abs, v))) > F(1, 5)
    assert F(3, 8) * (1 - A - sum(abs(x-y) for x, y in zip(u, v))) > F(1, 10)
    assert F(39, 100) * (1 + sum(map(abs, u))) < F(2, 5)

    h = {}
    cp = {1: b}
    dp = {}
    for j in range(len(H_NEG)):
        h[4*j+3] = enclose(F(H_POS[j], 10**18))
        h[-4*j-1] = enclose(F(H_NEG[j], 10**18) * A**(4*j+1))
        cp[4*j+5] = F(C_EXT[j], 10**18)
        dp[4*j+3] = F(D_EXT[j], 10**18)
    lattice = lattice_series(b)
    c = periodic_weights(cp, lattice)
    d = periodic_weights(dp, lattice)
    outer_powers = curve_powers(outer, F(1), min(min(h), min(c), min(d)),
                               max(max(h), max(c), max(d)))
    inner_powers = curve_powers(inner, A, min(h), max(h))
    zo, zi = outer.shifted(1), inner.shifted(1)
    ho, hi = evaluate(h, outer_powers), evaluate(h, inner_powers)
    ji = zi.conjugated() + hi
    jc = zo.conjugated() + ho - evaluate(c, outer_powers)
    jd = zo.scaled(-RATIO) - ho.conjugated() - evaluate(d, outer_powers)

    # Bound the omitted lattice terms using |G_(4j)| < 12, the binomial
    # theorem and the shift weight of the positive power of z.
    s = F(82, 100)**4
    m = LATTICE_TERMS + 1
    tail = 12 * s**m * ((4*m+1)/(1-s) + 4*s/(1-s)**2)
    tails = [0, tail * sum(map(abs, cp.values())), tail * sum(map(abs, dp.values()))]
    derivative_limit = F(44, 10**13)
    value_limit = F(1, 10**13)
    for label, jump, rest in zip(("inner", "outer C", "outer D"), (ji, jc, jd), tails):
        weighted = jump.upper() + rest
        value = jump.value_bound() + rest
        units = -((-weighted * 10**15) // 1)
        value_units = -((-value * 10**15) // 1)
        print(f"{label} jump has weighted norm <= {units} x 10^-15 "
              f"and absolute sum <= {value_units} x 10^-15")
        assert weighted < derivative_limit
        assert value < value_limit

    radial = 8 * value_limit
    tangential = F(5, 3) * (derivative_limit + F(4, 5) * value_limit)
    second_moment = 4 * (radial**2 + tangential**2)
    loss_gap = 256 * second_moment
    assert loss_gap < F(6, 10**20)
    assert F(10, 3) * loss_gap < F(5, 10**10)**2
    print("Certified 4 - Im(z) < 6 x 10^-20 and |z - 4i| < 5 x 10^-10")


if __name__ == "__main__":
    main()
