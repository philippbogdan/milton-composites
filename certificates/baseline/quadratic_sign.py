"""Order a real element of Q(sqrt(d)) by rational comparisons and squaring."""
from sympy import expand, radsimp, sqrt


def quadratic_sign(value, d):
    root = sqrt(d)
    reduced = expand(radsimp(value))
    b = reduced.coeff(root)
    a = reduced - b*root
    assert a.is_Rational and b.is_Rational and d > 0

    def rational_sign(q):
        return 0 if q == 0 else (1 if q > 0 else -1)

    sa, sb = rational_sign(a), rational_sign(b)
    if sa == 0:
        return sb
    if sb == 0 or sa == sb:
        return sa
    return sa * rational_sign(a*a - d*b*b)
