"""Verify the root inequalities used for the spatial compression and shear endpoint."""
from sympy import Poly, Rational as Q, Symbol, cancel, diff, sqrt

from quadratic_sign import quadratic_sign

q = Symbol("q", positive=True)
w_cubed = 3 * (1 + 2 * q**2)**3 / ((1 + 2 * q**3) * (1 + 2*q)**3)
log_derivative = cancel(diff(w_cubed, q) / w_cubed)
assert cancel(log_derivative -
              6*(1-q)**2*(2*q**2-1)/((1+2*q)*(1+2*q**2)*(1+2*q**3))) == 0
floor = Q(9997, 10000)
for location, limit in [(Q(5, 8), Q(6858, 6859)),
                        (1/sqrt(2), 48/(24+17*sqrt(2))),
                        (1, 1)]:
    w3 = w_cubed.subs(q, location)
    rho3 = w3 if quadratic_sign(w3-1, 2) <= 0 else 1/w3
    assert (rho3 - limit).simplify() == 0
    assert quadratic_sign(rho3 - floor**3, 2) > 0

x = Symbol("x")
ell = 1 + sqrt(5)
def polynomial(rho):
    return Poly(x**3 - ell*x**2 + rho*ell*x - 1, x)

assert polynomial(floor).eval(0) < 0
for point in [Q(31, 50), Q(124, 125)]:
    assert quadratic_sign(polynomial(floor).eval(point), 5) > 0
for point in [1, (1+sqrt(5))/2]:
    assert polynomial(1).eval(point).simplify() == 0
assert Q(31, 50) / Q(124, 125) == Q(5, 8)
assert quadratic_sign(Q(5, 8) - 2/(1+sqrt(5)), 5) > 0
