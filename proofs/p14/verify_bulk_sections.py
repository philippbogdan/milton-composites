"""Exact certificates for full bulk sections at prescribed finite shear."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import edge_shears, matrix_pair, shear_shift


def verify_opposed_planar_sections():
    f, t, c = sp.symbols("f t c", positive=True)
    p = 1-f
    d, beta = p+f*t, f+p*t
    alpha, alpha_prime = t/d, (t+c*beta)/(c+d)
    h, j = p*c/(1+f*c), p*c*t/(t+f*c)
    large_bulk = sp.symbols("large_bulk", positive=True)
    for soft_shift, expected in [(1, h), (1/t, j)]:
        bulk = sp.limit(shifted_mean(large_bulk, 1/c, f, soft_shift), large_bulk, sp.oo)
        assert sp.factor(1/bulk-expected) == 0
    assert sp.factor(1/shifted_mean(1, 1/t, f, 0)-beta) == 0
    assert sp.factor(1/shifted_mean(1, 1/t, f, 1/c)-alpha_prime) == 0
    assert sp.factor(alpha*(f+p/t)-1) == 0
    assert sp.factor(beta-alpha-f*p*(1-t)**2/d) == 0
    ratio = (alpha_prime-alpha)*(beta+j)/((h-j)*(beta-alpha))
    formula = (1+f*c)*((t+f*c)*beta+p*c*t)/(c*f*p*(1-t)*(c+d))
    assert sp.factor(ratio-formula) == 0
    assert sp.factor(f*beta+p*t-t-f**2*(1-t)) == 0

    w = sp.symbols("w")
    polynomial_low = (w+h)**2-(alpha+h)*(beta+h)
    polynomial_high = (w+j)**2-(alpha_prime+j)*(beta+j)
    gap = (h-j)*(alpha+beta-2*w)-(alpha_prime-alpha)*(beta+j)
    assert sp.factor(polynomial_high-polynomial_low-gap) == 0
    trial_shift = 1+f/(3*p)
    trial_inverse = 1/shifted_mean(1, 1/t, f, trial_shift)
    assert sp.factor(trial_inverse-(beta+alpha*d*trial_shift)/(1+d*trial_shift)) == 0
    assert sp.factor(3*p*(d*trial_shift-1)-f*((1+2*p)*t-2*p)) == 0

    endpoints = [matrix_pair(2, first, second, Q(1,2)) for first, second in [
        ((Q(2), Q(1,2)), (Q(1), Q(1))), ((Q(1), Q(1)), (Q(2), Q(1,2)))]]
    assert endpoints == [(Q(11,8), Q(9,13)), (Q(7,5), Q(9,13))]
    # In this case the triangular trial supplies the crossing missed by the two square grains.
    values = {f: Q(1,10), t: Q(1,500), c: Q(1,30)}
    w_low = (sp.sqrt((alpha+h)*(beta+h))-h).subs(values)
    w_high = (sp.sqrt((alpha_prime+j)*(beta+j))-j).subs(values)
    assert 1/w_high > 30 > 29 > 1/w_low > 28 > 19 > 1/trial_inverse.subs(values)


def verify_bulk_sections():
    t = sp.symbols("t", positive=True)
    f = t/(1+t)
    for d, first, second, expected in (
        (2, (Q(3), Q(2)), (Q(7), Q(1)),
         (Q(13,3), Q(31,7), Q(25,18), Q(57,41), Q(46,33), Q(200,143))),
        (3, (Q(1,2), Q(3,2)), (Q(3), Q(1)),
         (Q(46,37), Q(4,3), Q(1371,1120), Q(71,58), Q(333,272), Q(1139,930))),
    ):
        k_low, m2 = matrix_pair(d, second, first, f)
        k_high, m1 = matrix_pair(d, first, second, 1-f)
        lower, edge1 = edge_shears(d, first, second, 1-f)
        edge2, upper = edge_shears(d, second, first, f)
        assert sp.cancel(m1-edge1) == sp.cancel(m2-edge2) == 0
        assert tuple(sp.factor(q.subs(t, 1)) for q in
                     (k_low, k_high, lower, m2, m1, upper)) == expected
        if d == 2:
            gap = 5*t/((13*t+20)*(16*t+25))
            overlap = t*(16*t**2+27*t+32)/(2*(t+2)*(4*t+5)*(32*t**2+75*t+36))
            down, up = 8*t-5, 16-5*t
        else:
            gap = t/(2*(13*t+16)*(61*t+75))
            overlap = t*(117*t**2+571*t+612)/(10*(7*t+9)*(13*t+15)*(117*t**2+236*t+112))
            down, up = 13*t-9, 68-9*t
        assert sp.cancel(m1-m2-gap) == sp.cancel(upper-lower-overlap) == 0
        for expression in (gap, overlap, (m2-lower)/down, (upper-m1)/up, k_high-k_low):
            assert sp.factor(expression).is_positive is True

        k, m = sp.symbols("k m", positive=True)
        alpha = sp.symbols("alpha", real=True)
        shift = shear_shift(d, k, m)
        slope = (shift.diff(m)+alpha*shift.diff(k))/(m+shift)**2
        w = Q(2,d+2)
        var = w*(1-w)*(2/(d*(k+2*Q(d-1,d)*m))-2/(d*m))**2
        endpoints = tuple(sp.solve(expr.subs({k: 1, m: 1}), alpha)[0]
                          for expr in (slope, slope-var))
        assert endpoints == ((Q(-1,2), 0) if d == 2 else (Q(-41,10), Q(-61,18)))

    u, p, delta, x, y, w = sp.symbols("u p delta x y w")
    mean = w*x+(1-w)*y
    a = (1-p)*delta

    def g(z):
        return u+p*delta/(1+a*z)

    common = p*(1-p)**2*delta**3*w*(1-w)*(x-y)**2
    arithmetic = w*g(x)+(1-w)*g(y)
    harmonic = 1/(w/g(x)+(1-w)/g(y))
    arithmetic_gap = common/sp.prod(1+a*z for z in (x, y, mean))
    harmonic_gap = common*u*harmonic*g(mean)/sp.prod(u+p*delta+u*a*z for z in (x, y, mean))
    assert sp.factor(arithmetic-g(mean)-arithmetic_gap) == 0
    assert sp.factor(harmonic-g(mean)-harmonic_gap) == 0
    spatial = [(Q(4,3), Q(1)), (Q(3,5), Q(6,5))]
    assert [matrix_pair(3, phase, spatial[1-i], Q(1,2)) for i, phase in enumerate(spatial)] == [
        (Q(188,207), Q(23,21)), (Q(32,35), Q(23,21))]
    verify_opposed_planar_sections()
    print("The bulk sections and the criterion for all opposed planar phases are verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_bulk_sections()
