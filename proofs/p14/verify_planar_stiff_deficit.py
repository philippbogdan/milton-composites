"""Two-normal planar grains with complementary diverging bulk and shear."""

import sympy as sp

from verify_bounds import Q
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left-right) == 0


def verify_planar_stiff_deficit():
    x, y, l, m, f, z = sp.symbols("x y l m f z", positive=True)
    phi = 1-f
    k, n = 1/x, 1/y
    a = 1/(k+m)
    b = (1/m+a)/2
    c = a/sp.sqrt(2)
    t, h = n-m, l-k
    denominator = 1+f*b*t
    S = m+phi*t/denominator
    v = -f*c*t/denominator
    gamma = phi*h/(1+f*h*(a-f*c**2*t/denominator))

    A, B, D = (l+2*f*m)/phi, sp.sqrt(2)*m, (2-f)*m/f
    for entry, target in [(k+gamma, A), (gamma*v, B), (S+gamma*v**2, D), (S, D)]:
        num, den = sp.cancel(entry).as_numer_denom()
        # No relative-rate assumption on the two diverging moduli.
        at_origin = den.subs({x: 0, y: 0})
        assert sp.factor(at_origin.subs(f, 1/(1+z))).is_nonzero
        equal(num.subs({x: 0, y: 0})/at_origin, target)

    K_B = (l+f*m)/phi
    K_o = A-B**2/D
    d = D-B**2/(A+D)
    equal(K_o, (l+f*m/(1-f/2))/phi)
    equal(K_o-K_B, f**2*m/(phi*(2-f)))
    equal((D-d)/2, m**2/(A+D))
    equal((l+m)/(A+D), (l+m)*phi*f/(f*l+(3*f**2-3*f+2)*m))
    u, gap = sp.symbols("u gap", positive=True)
    equal((1-m/u).subs(u, (phi*(K_B+gap)-l)/f), gap/(gap+f*m/phi))
    inner = (l+m)/z-m
    lower_shift = shear_shift(2, inner, m)
    equal(lower_shift, m*(l+m-m*z)/(l+m+m*z))
    equal(D-(m+phi*lower_shift)/f, 2*phi*m**2*z/(f*(l+m+m*z)))

    example = {f: Q(1, 2), m: 1, l: 1}
    bulk, first, second = [sp.cancel(t.subs(example)) for t in (K_o, d, D)]
    assert (bulk, first, second) == (Q(10, 3), Q(19, 7), 3)
    shear = 1/(sp.sqrt((1/first+1/bulk)*(1/second+1/bulk))-1/bulk)
    equal(shear, 30/(sp.sqrt(381)-9))
    assert shear < (first+second)/2 < second
    print("Planar complementary stiff limits give a shear deficit at every bulk above the minimum.")
    print("At half fractions and bulk 10/3 the square grain gives shear 30/(sqrt(381)-9).")


if __name__ == "__main__":
    verify_planar_stiff_deficit()
