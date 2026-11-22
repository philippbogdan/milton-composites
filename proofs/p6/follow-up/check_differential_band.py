"""Certify the moving laminate ply for the interval in DIFFERENTIAL.md."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

import sympy as sp


SCALE = 10**18


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed interval [lo/SCALE, hi/SCALE] with outward integer rounding."""

    lo: int
    hi: int

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        corners = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(corners)//SCALE, -((-max(corners))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0
        return self * Interval(SCALE**2//other.hi, -((-SCALE**2)//other.lo))

    def sqrt(self):
        assert self.lo > 0
        return Interval(isqrt(self.lo*SCALE), 1 + isqrt(self.hi*SCALE))


def interval(value):
    if isinstance(value, Interval):
        return value
    if isinstance(value, int):
        return Interval(value*SCALE, value*SCALE)
    value = Fraction(value)
    n, d = value.as_integer_ratio()
    return Interval(n*SCALE//d, -((-n*SCALE)//d))


def middle_coefficients():
    h, r, k, x, y, z = sp.symbols("h r k x y z")
    ell = h-k
    t, w = 1-h, h-r
    g = (k-r)/(k-ell)
    A = (k-w)*(t-h)
    E = ((1-r)*ell-A)/g
    Z = (ell*((1-r)*k-(1-g)*E)+(k-ell)*t*w)/k
    My = (r-w)*(A+Z-(1-k)*w)/(k-w)
    target = h*(1+h-3*r)/3
    polynomial = sp.cancel(3*k*(r-k)*(My-target))
    centered = polynomial.subs({h: x+sp.Rational(467, 1000),
                                r: y+sp.Rational(81, 200),
                                k: z+sp.Rational(17, 40)})
    coeffs = sp.Poly(centered, z).all_coeffs()
    assert len(coeffs) == 3
    return [[(powers, interval(c)) for powers, c in sp.Poly(p, x, y).terms()]
            for p in coeffs]


def interval_powers(v):
    out = [interval(1)]
    for _ in range(4):
        out.append(out[-1]*v)
    return out


def inverse_T(h, old):
    t = 1-h
    b = 1+h+2*(t-old)
    c = h*(1+t-old)
    return 2*c/(b+(b*b-4*c).sqrt())


def check_box(h, r, coeffs):
    x = interval_powers(h-Fraction(467, 1000))
    y = interval_powers(r-Fraction(81, 200))
    a, b, c = [sum(cij*x[i]*y[j] for (i, j), cij in terms) for terms in coeffs]
    assert a.lo > 0 and b.hi < 0
    k = interval(Fraction(17, 40)) + 2*c/(-b+(b*b-4*a*c).sqrt())
    t, w, ell = 1-h, h-r, h-k
    A = (k-w)*(t-h)
    B = (1-r)*ell-A
    j = (1-k)*w
    V = 2*h*h-3*h*k-2*h-k*r+3*k
    tests = [ell, k-r, r-w, t-h, B, (k-r)*ell*(1-ell)-(k-ell)*B, j-A, V]
    return [test.lo for test in tests]


def valid_boxes(h, r, coeffs, depth=0):
    mins = check_box(h, r, coeffs)
    if min(mins) > 0:
        yield mins
        return
    initial = inverse_T(h, inverse_T(h, h))
    target = (h+Fraction(3, 4))/3
    if r.hi < initial.lo or r.lo > target.hi:
        return
    assert depth < 16, (h, r, mins)
    if h.hi-h.lo >= r.hi-r.lo:
        m = (h.hi+h.lo)//2
        for child in [Interval(h.lo, m), Interval(m, h.hi)]:
            yield from valid_boxes(child, r, coeffs, depth+1)
    else:
        m = (r.hi+r.lo)//2
        for child in [Interval(r.lo, m), Interval(m, r.hi)]:
            yield from valid_boxes(h, child, coeffs, depth+1)


def run():
    coeffs = middle_coefficients()
    # Mesh width 1/200000 on each parameter axis.
    step = SCALE//200000
    h_start = 4662*SCALE//10000
    h_stop = 4679*SCALE//10000
    minima = [SCALE]*8
    count = 0
    for a in range(h_start, h_stop, step):
        h = Interval(a, min(a+step, h_stop))
        initial = inverse_T(h, inverse_T(h, h))
        target = (h+Fraction(3, 4))/3
        start = initial.lo//step*step
        for b in range(start, target.hi, step):
            r = Interval(b, min(b+step, target.hi))
            for mins in valid_boxes(h, r, coeffs):
                minima = [min(x, y) for x, y in zip(minima, mins)]
                count += 1
    print(f"{count} boxes; lower numerators with denominator {SCALE}: {minima}")


if __name__ == "__main__":
    run()
