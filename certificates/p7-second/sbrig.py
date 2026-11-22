"""Rigorous arithmetic for real Laurent series in weighted l^1 norms (python-flint ball arithmetic).

A series is f = w^lo P(w) + E_t + E_s, where P is an arb_poly (ball coefficients, so rounding is accounted for),
||E_t||_tau <= et and ||E_s||_sigma <= es, with ||f||_x = sum_k |f_k| x^{|k|}.  The two weights are
SIG = 1 + 2^-20 (the working norm of the proof) and TAU = 1 + 2^-11 (a stronger norm used for the reference fields,
so that one derivative of an enclosed tail is still bounded in the working norm, see CN below).
All norms returned are exact arb numbers that are upper bounds.
"""
from flint import arb, arb_poly, arb_mat, ctx, fmpz, fmpq

ctx.prec = 256

SIG = arb(1) + arb((1, -20))
TAU = arb(1) + arb((1, -11))
# sup_{k>=0} k (SIG/TAU)^k <= 1/(e log(TAU/SIG)) <= TAU/(e (TAU-SIG))  since log(x) >= 1 - 1/x
CN = (TAU / (arb(2.718) * (TAU - SIG))).upper()

_W = {}


def wpow(base, k):
    """upper bound of base^|k| (exact arb)"""
    k = abs(k)
    key = id(base)
    tab = _W.get(key)
    if tab is None:
        tab = [arb(1)]
        _W[key] = tab
    while len(tab) <= k:
        tab.append((tab[-1] * base).upper())
    return tab[k]


def up(x):
    return arb(x).upper()


def exact(q):
    """arb from int / fmpq / Fraction / (man, exp)"""
    if isinstance(q, tuple):
        return arb(q)
    if isinstance(q, int):
        return arb(q)
    if isinstance(q, fmpq):
        return arb(q.p) / arb(q.q)
    from fractions import Fraction
    if isinstance(q, Fraction):
        return arb(q.numerator) / arb(q.denominator)
    return arb(q)


class LS:
    __slots__ = ('lo', 'p', 'et', 'es')

    def __init__(self, lo, p, et=None, es=None):
        self.lo = lo
        self.p = p if isinstance(p, arb_poly) else arb_poly(list(p))
        self.et = arb(0) if et is None else up(et)
        self.es = arb(0) if es is None else up(es)

    # ---------------------------------------------------------------- construction
    @staticmethod
    def from_dict(d):
        if not d:
            return LS(0, arb_poly([]))
        lo = min(d)
        hi = max(d)
        c = [arb(0)] * (hi - lo + 1)
        for k, v in d.items():
            c[k - lo] = v if isinstance(v, arb) else exact(v)
        return LS(lo, arb_poly(c))

    @staticmethod
    def const(x):
        return LS(0, arb_poly([x if isinstance(x, arb) else exact(x)]))

    def coeffs(self):
        return self.p.coeffs()

    def items(self):
        for i, c in enumerate(self.p.coeffs()):
            if not c.is_zero():
                yield self.lo + i, c

    def coef(self, k):
        i = k - self.lo
        cs = self.p.coeffs()
        if 0 <= i < len(cs):
            return cs[i]
        return arb(0)

    def hi(self):
        return self.lo + max(self.p.degree(), 0)

    # ---------------------------------------------------------------- norms
    def pnorm(self, base):
        s = arb(0)
        for k, c in self.items():
            s += c.abs_upper() * wpow(base, k)
        return s.upper()

    def norm(self, which='s'):
        """upper bound of the full norm (polynomial part and error terms) in SIG ('s') or TAU ('t')"""
        if which == 's':
            return (self.pnorm(SIG) + self.et + self.es).upper()
        assert self.es.is_zero(), "TAU norm of a series with a SIG-only error"
        return (self.pnorm(TAU) + self.et).upper()

    def err(self):
        return (self.et + self.es).upper()

    # ---------------------------------------------------------------- algebra
    def _align(self, other):
        lo = min(self.lo, other.lo)
        a = self.p if self.lo == lo else arb_poly([arb(0)] * (self.lo - lo) + self.p.coeffs())
        b = other.p if other.lo == lo else arb_poly([arb(0)] * (other.lo - lo) + other.p.coeffs())
        return lo, a, b

    def __add__(self, other):
        lo, a, b = self._align(other)
        return LS(lo, a + b, self.et + other.et, self.es + other.es)

    def __neg__(self):
        return LS(self.lo, -self.p, self.et, self.es)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, x):
        x = x if isinstance(x, arb) else exact(x)
        ax = x.abs_upper()
        return LS(self.lo, self.p * x, self.et * ax, self.es * ax)

    def __mul__(self, other):
        p = self.p * other.p
        lo = self.lo + other.lo
        if self.et.is_zero() and self.es.is_zero() and other.et.is_zero() and other.es.is_zero():
            return LS(lo, p)
        Pt, Qt = self.pnorm(TAU), other.pnorm(TAU)
        Ps, Qs = self.pnorm(SIG), other.pnorm(SIG)
        et = Pt * other.et + self.et * Qt + self.et * other.et
        es = Ps * other.es + self.es * Qs + self.es * (other.et + other.es) + self.et * other.es
        return LS(lo, p, et, es)

    def N(self):
        """w d/dw.  The TAU error becomes a SIG error times CN; a SIG error cannot be differentiated."""
        assert self.es.is_zero(), "cannot differentiate a SIG-only error"
        cs = self.p.coeffs()
        new = [c * (self.lo + i) for i, c in enumerate(cs)]
        return LS(self.lo, arb_poly(new), 0, self.et * CN)

    def R(self):
        """p(w) -> p(1/w)"""
        cs = self.p.coeffs()
        if not cs:
            return LS(0, arb_poly([]), self.et, self.es)
        hi = self.lo + len(cs) - 1
        return LS(-hi, arb_poly(cs[::-1]), self.et, self.es)

    def re(self):
        """(f + Rf)/2: the real part on the circle of a series with real coefficients"""
        return (self + self.R()).scale(arb(1) / 2)

    def pplus(self):
        cs = self.p.coeffs()
        if self.lo >= 0:
            return LS(self.lo, self.p, self.et, self.es)
        cut = -self.lo
        return LS(0, arb_poly(cs[cut:]) if cut < len(cs) else arb_poly([]), self.et, self.es)

    def trunc(self, L, tiny=None):
        """keep |k| <= L (and drop coefficients with |c| < tiny); dropped mass goes to the TAU error
        (or to the SIG error if the series has one, which keeps the bound valid in the SIG norm)."""
        keep = {}
        drop = arb(0)
        base = TAU if self.es.is_zero() else SIG
        for k, c in self.items():
            if abs(k) <= L and (tiny is None or not (c.abs_upper() < tiny)):
                keep[k] = c
            else:
                drop += c.abs_upper() * wpow(base, k)
        out = LS.from_dict(keep)
        if base is TAU:
            out.et = up(self.et + drop)
            out.es = self.es
        else:
            out.et = self.et
            out.es = up(self.es + drop)
        return out

    def midpoint(self, bits):
        """exact dyadic rounding of the ball midpoints to multiples of 2^-bits (a new exact series, no error terms)"""
        d = {}
        for k, c in self.items():
            m = (c.mid() * arb(2) ** bits + arb(1) / 2).floor()
            z = int(m.unique_fmpz())
            if z:
                d[k] = arb((z, -bits))
        return LS.from_dict(d)

    def to_float(self):
        return {k: float(c.mid()) for k, c in self.items()}


def norm_bound_series(d, base):
    return sum((exact(v).abs_upper() * wpow(base, k) for k, v in d.items()), arb(0)).upper()
