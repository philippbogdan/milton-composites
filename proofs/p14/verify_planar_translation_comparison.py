"""Symbolic comparison of Fable's four translation tests and the planar projection."""

import sympy as sp

from planar_translation_vertices import PlanarTranslation


def equal(x, y):
    assert sp.factor(x-y) == 0


def normalized_limit(upper1, upper2, lower):
    A, B = upper1
    C, D = upper2
    a, b = (A-lower[0])/(C-A), (D-lower[1])/(B-D)
    return sp.factor(a*b/(1+a+b))


def curve(x, upper1, upper2, lower):
    A, B = upper1
    C, D = upper2
    u = (x-A)/(C-A)
    s = normalized_limit(upper1, upper2, lower)
    return sp.factor(D+(B-D)*s*(1-u)/(s+u))


def projection(matrix, core, x, core_bulk_larger):
    k, m = matrix
    l, n = core
    a, eta = 1/(k+m), 1/m-1/(k+m)
    if core_bulk_larger:
        rho = (l-k)*(l+n)*(k*m+k*n+2*m*n)/((l+m)*(n-m)*(l*m+l*n+2*m*n))
        gamma = (l-k)*(k+m)/(l+m)-rho/(2/(n-m)+1/m+a)
    else:
        rho = (l-k)*(k+m)*n/((l+m)*m*(n-m))
        gamma = -eta/a**2
    tau = a-1/(k+x)
    return sp.factor(1/(1/(m+k*m/(k+2*m))-rho*tau/(2*(1-gamma*tau)))-m)


def symbolic():
    k, l, m, n, x = sp.symbols("k l m n x", positive=True)
    a, b, H, T = sp.symbols("a b H T", positive=True)
    for ordered in (True, False):
        if ordered:
            # II gives the lower and I the upper shear shift.
            low_u = ((1/n, 2*l*m/(l+2*m)), (1/m, 2*k*m/(k+2*m)))
            low_l = ((-1/k, -2*m), (-1/l, -2*n))
            high_u = ((m, 1/k+1/n), (n, 1/l+1/n))
            total = [normalized_limit(*low_u, z) for z in low_l]
            diff = sp.factor(total[0]-total[1])
            substitution = {k: a, l: a+H, m: b, n: b+T}
            lower = curve(1/x, *low_u, low_l[1])/2
            upper = 1/(2*curve(x, *high_u, (0, 0))-1/n)
        else:
            # III gives the lower and IV the upper shear shift.
            low_u = ((m, 4*m*(k+m)/(k+2*m)), (n, 4*m*(l+m)/(l+2*m)))
            high_u = ((1/n, 1/l+1/(2*n)), (1/m, 1/k+1/(2*n)))
            high_l = ((-1/k, -1/(2*m)), (-1/l, -1/(2*n)))
            total = [normalized_limit(*high_u, z) for z in high_l]
            diff = sp.factor(total[1]-total[0])
            substitution = {l: a, k: a+H, m: b, n: b+T}
            lower = curve(x, *low_u, (0, 0))/2-m
            upper = 1/(2*curve(1/x, *high_u, high_l[0]))
        # The larger-bulk lower-test constituent gives the smaller s in
        # both tests with two lower matrices, for every ordered positive input.
        num, den = sp.fraction(diff)
        assert sp.expand(num.subs(substitution)).is_positive
        assert sp.expand(den.subs(substitution)).is_positive
        equal(lower, projection((k, m), (l, n), x, ordered))
        equal(upper, projection((l, n), (k, m), x, not ordered))


def vertex_checks():
    from fractions import Fraction as F
    for data in ((1, 1, 2, 2), (2, 1, 1, 2), (100, F(1, 100), 4, 1),
                 (F(1, 3), F(4, 9), 5, F(21, 4)), (53, F(1, 20), F(3, 7), 11)):
        k, m, l, n = (sp.Rational(v) for v in data)
        system = PlanarTranslation((k, m), (l, n))
        for j in range(11):
            x = ((10-j)*m+j*n)/10
            lo, hi = system.shear_shifts(x)
            equal(lo, projection((k, m), (l, n), x, l > k))
            equal(hi, projection((l, n), (k, m), x, k > l))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    symbolic()
    vertex_checks()
    print("Both orderings: symbolic equality of four translation tests and projection bounds verified.")
