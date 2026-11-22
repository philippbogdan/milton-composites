"""Exact checks for singular bulk sections, planar translation and tensor estimates."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import edge_shears


def same(first, second):
    assert sp.cancel(first - second) == 0


def check_fourier_lifts():
    for d in (2, 3):
        n = sp.Matrix(sp.symbols(f"n0:{d}"))
        u = sp.Matrix(sp.symbols(f"u0:{d}"))
        strain = (n*u.T + u*n.T)/2
        dev = strain - sp.trace(strain)*sp.eye(d)/d
        same(sp.trace(dev*dev),
             n.dot(n)*u.dot(u)/2 + (Q(1, 2)-Q(1, d))*n.dot(u)**2)

    n = sp.Matrix(sp.symbols("n0:2"))
    a, b = sp.symbols("a b")
    deviator = sp.Matrix([[a, b], [b, -a]])
    lift = n*(deviator*n).T + (deviator*n)*n.T
    assert (lift - sp.trace(lift)*sp.eye(2)/2 - n.dot(n)*deviator).applyfunc(sp.expand) == sp.zeros(2)


def check_endpoint_rates():
    a, q, k, h, f = sp.symbols("a q k h f", positive=True)
    phi = 1-f
    bulk = sp.cancel(shifted_mean(a, 1/q, f, h))
    corner = {a: 0, q: 0}
    same(bulk.subs(corner), phi*h/f)
    same(sp.diff(bulk, a).subs(corner), 1/f)
    same(sp.diff(bulk, q).subs(corner), -phi*h**2/f**2)
    h1, h2 = sp.symbols("h1 h2", positive=True)
    derivative = sp.Matrix([[1/f, -phi*s**2/f**2] for s in (h1, h2)])
    same(derivative.det(), phi*(h1**2-h2**2)/f**3)

    t = sp.Symbol("t", positive=True)
    single = shifted_mean(k, t, f, h)
    same((k+phi*h)/f - single, phi*(k+h)**2/(f*(f*t+phi*k+h)))
    same(single - single.subs(t, 0), phi*(k+h)**2*t/((phi*k+h)*(phi*k+f*t+h)))
    l = sp.Symbol("l", positive=True)
    same(f*k+phi*l - shifted_mean(k, l, f, t), f*phi*(k-l)**2/(phi*k+f*l+t))


def check_spatial_sections():
    t = sp.Symbol("t", positive=True)
    f = t/(1+t)

    def endpoints(r):
        first, second = (Q(0), r), (sp.oo, Q(1))
        lower, m1 = edge_shears(3, first, second, 1-f)
        m2, upper = edge_shears(3, second, first, f)
        same(m1, shifted_mean(r, 1, f, 2*r/3))
        same(m2, shifted_mean(r, 1, f, Q(3, 2)))
        return lower, m2, m1, upper

    half = tuple(sp.factor(v.subs(t, 1)) for v in endpoints(Q(5, 2)))
    assert half == (Q(431, 272), Q(41, 26), Q(65, 41), Q(35, 22))
    lower, m2, m1, upper = half
    assert m2 < lower < m1 < upper
    lower, m2, m1, upper = endpoints(Q(16, 7))
    same(m1-m2, 81*t/(7*(35*t+53)*(53*t+80)))
    same(upper-lower, 81*t*(80*t**2+2551*t+3920) /
         (35*(5*t+8)*(23*t+32)*(560*t**2+1177*t+455)))
    for difference in (m1-lower, upper-m2, m1-m2, upper-lower):
        assert sp.factor(difference).is_positive is True


def check_planar_translations():
    for shift, expected in (
        (Q(1, 2), (Q(6, 5), sp.oo, Q(14, 9), 2, Q(26, 19), Q(62, 45), Q(114, 25), Q(23, 5))),
        (-Q(1, 7), (Q(21, 4), Q(14, 9), sp.oo, Q(7, 8), Q(91, 8), Q(217, 18), Q(399, 344), Q(322, 277))),
    ):
        def translate(value, sign):
            compliance = 1/Q(value) + sign*shift
            return 1/compliance if compliance else sp.oo

        inputs = [(3, 1), (2, -1), (7, 1), (1, -1),
                  (Q(13, 3), 1), (Q(31, 7), 1), (Q(57, 41), -1), (Q(46, 33), -1)]
        assert tuple(translate(value, sign) for value, sign in inputs) == expected


def verify_single_modulus_limits():
    check_fourier_lifts()
    check_endpoint_rates()
    check_spatial_sections()
    check_planar_translations()
    print("Bulk and planar shear Fourier lifts, sharp endpoint rates and both planar translations pass.")
    print("The spatial bulk interval [4/3,10/3] and all-fraction shear overlaps pass.")


if __name__ == "__main__":
    verify_single_modulus_limits()
