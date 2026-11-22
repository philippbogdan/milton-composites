"""Weighted Laurent enclosures for the periodic Cauchy kernel."""

from fractions import Fraction as F
from functools import lru_cache
from flint import arb


UNIT = 1 << 125
WEIGHT_UNIT = 1 << 40
NU = F(33, 32)
SIGMA = 1 + F(1, 1 << 20)
CAP = 192
SMALL = 1 << 25


def ceildiv(n, d):
    return -((-n) // d)


@lru_cache(None)
def weight(n, strong=True):
    base = NU if strong else SIGMA
    return ceildiv(WEIGHT_UNIT * base.numerator**n, base.denominator**n)


def norm(coeff, weighted):
    return ceildiv(sum(abs(x) * weight(abs(i)+abs(j), weighted) for (i, j), x in coeff.items()),
                   WEIGHT_UNIT)


class Poly:
    """Real Laurent coefficients in (target,source) plus a Wiener-norm error ball."""

    def __init__(self, coeff, error=0, weighted=True):
        self.coeff = {key: x for key, x in coeff.items() if x}
        self.error = error
        self.weighted = weighted
        self.size = norm(self.coeff, weighted)

    def upper(self):
        return F(self.size + self.error, UNIT)

    def mid(self):
        return Poly(self.coeff, weighted=self.weighted)

    def inflate(self, radius):
        return Poly(self.coeff, self.error + ceildiv(radius.numerator*UNIT, radius.denominator),
                    self.weighted)

    def working(self, limit=None):
        if limit is None:
            return Poly(self.coeff, self.error, False)
        keep = {key: x for key, x in self.coeff.items() if max(map(abs, key)) <= limit}
        loss = norm({key:x for key,x in self.coeff.items() if key not in keep}, False)
        return Poly(keep, self.error + loss, False)

    def __add__(self, other):
        assert self.weighted == other.weighted
        out = self.coeff.copy()
        for key, x in other.coeff.items():
            out[key] = out.get(key, 0) + x
        return Poly(out, self.error + other.error, self.weighted)

    def __neg__(self):
        return Poly({k: -x for k, x in self.coeff.items()}, self.error, self.weighted)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        assert self.weighted == other.weighted
        out = {}
        for (i, j), x in self.coeff.items():
            for (k, l), y in other.coeff.items():
                key = (i+k, j+l)
                out[key] = out.get(key, 0) + x*y
        propagated = self.error*(other.size+other.error) + self.size*other.error
        return rounded_product(out, propagated, self.weighted)

    def scaled(self, factor):
        return self * scalar(factor, weighted=self.weighted)

    def conjugate(self):
        return Poly({(-i, -j): x for (i, j), x in self.coeff.items()}, self.error, self.weighted)

    def project(self, exterior):
        return Poly({(i,j): x for (i,j), x in self.coeff.items() if (i < 0) == exterior},
                    self.error, self.weighted)

    def apply_kernel(self, density):
        """Constant coefficient in the source variable of K(w,v) density(v)."""
        assert self.weighted == density.weighted
        out = {}
        for (i,j), x in self.coeff.items():
            y = density.coeff.get((-j,0))
            if y:
                key = (i,0)
                out[key] = out.get(key, 0) + x*y
        propagated = self.error*(density.size+density.error) + self.size*density.error
        return rounded_product(out, propagated, self.weighted)


def rounded_product(raw, propagated, weighted):
    coeff = {}
    discarded = {}
    for key, x in raw.items():
        y = (x + UNIT//2) // UNIT
        if weighted and (max(map(abs, key)) > CAP or abs(y) < SMALL):
            y = 0
        if y:
            coeff[key] = y
        remainder = x - UNIT*y
        if remainder:
            discarded[key] = remainder
    return Poly(coeff, ceildiv(propagated + norm(discarded, weighted), UNIT), weighted)


def rational_poly(values, weighted=True):
    coeff = {}
    error = 0
    for key, value in values.items():
        value = F(value)*UNIT
        coeff[key] = value.numerator // value.denominator
        if value.denominator != 1:
            error += weight(sum(map(abs, key)), weighted)
    return Poly(coeff, ceildiv(error, WEIGHT_UNIT), weighted)


def scalar(lo, hi=None, weighted=True):
    if hi is None:
        hi = lo
    lower, upper = (UNIT*lo)//1, -((-UNIT*hi)//1)
    mid = (lower + upper)//2
    return Poly({(0,0): mid}, upper-mid, weighted)


def lattice_data(b, count):
    """The Eisenstein series G_4 and the Weierstrass recurrence."""
    pi = arb.pi()
    expq = (-2 * pi).exp()
    assert expq < arb(1)/100
    def term(n):
        return n**3 * expq**n / (1-expq**n)

    tail = 2*term(17)
    g4 = pi**4/45 * (1+240*(sum(term(j) for j in range(1,17)) + arb(0, tail)))
    c = [arb(0), 3*g4]
    for j in range(2, count+1):
        c.append(6*sum(c[k]*c[j-k] for k in range(1,j)) / ((4*j-2)*(4*j-3)-12))

    def enclosure(x):
        center = int((x.mid()*UNIT).floor().unique_fmpz())
        radius = int(abs(x*UNIT-center).upper().ceil().unique_fmpz())
        return Poly({(0,0): center}, radius)

    delta = (arb(b.denominator)/(4*pi*b.numerator)).sqrt()
    return enclosure(delta), [scalar(0)] + [enclosure(c[j]/(4*j-1)) for j in range(1,count+1)]
