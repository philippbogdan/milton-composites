"""Two oblique laminate normals and a planar fluid of higher bulk modulus."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left-right) == 0


def check_arbitrary_angles():
    k, m, n, h, w, q = sp.symbols("k m n h w q", positive=True)
    p, t = 1-q, n-m
    a = 1/(k+m)
    b = 1/m-(1/m-a)*w**2
    d = 1+q*b*t
    S = sp.factor(m+p*t/d)
    v = -q*a*w*t/d
    gamma = p*h/(1+q*h*(a-q*a**2*w**2*t/d))
    eta = sp.factor(gamma/(1+gamma*(1/k+v**2/S)))
    shift = 1/((1-q*w**2)/m+q*w**2/n)
    equal(1/(1/k-eta/k**2), shifted_mean(k, k+h, q, shift))
    equal(shift.subs(w, 1/sp.sqrt(2)), 2*m*n/(q*m+(2-q)*n))

    z, eps, s = sp.symbols("z eps s", positive=True)
    for u in [0, k]:
        X = shifted_mean(m, n, z, u)
        equal((X-n)*(m+u)/((m-n)*(X+u)), z)
        equal(sp.diff(shifted_mean(s+eps, s, z, u), eps).subs(eps, 0), z)
    gf = q*(1-z)
    inner_bulk = shifted_mean(k, k+h, gf, n)
    outer_core = p/(1-gf)
    equal((1-outer_core)+outer_core*gf, q)
    bulk = shifted_mean(inner_bulk, k, outer_core, m)
    equal(bulk, shifted_mean(k, k+h, q, shifted_mean(m, n, z, k)))


def verify_higher_bulk_fluid():
    check_arbitrary_angles()
    k, m, h, n, f = sp.symbols("k m h n f", positive=True)
    p = 1-f
    a = 1/(k+m)
    b = (1/m+a)/2
    c = a/sp.sqrt(2)
    vectors = [sp.Matrix([1, s])/sp.sqrt(2) for s in [-1, 1]]
    assert sum((v*v.T/2 for v in vectors), sp.zeros(2)) == sp.eye(2)/2
    assert sum(vectors, sp.zeros(2, 1))/2 == sp.Matrix([1/sp.sqrt(2), 0])
    t = n-m
    d = 1+f*b*t
    S = sp.factor(m+p*t/d)
    v = -f*c*t/d
    gamma = p*h/(1+f*h*(a-f*c**2*t/d))
    eta = gamma/(1+gamma*(1/k+v**2/S))
    equal(S, shifted_mean(m, n, f, shear_shift(2, k, m)))
    # Verify the Schur complement in (2) before specializing to a fluid.
    g0, g1, g2, beta, tau, mass = sp.symbols("a b c h t q", nonzero=True)
    gram = sp.Matrix([[g0, g2, 0], [g2, g1, 0], [0, 0, g1]])
    matrix = sp.diag(1/beta, 1/tau, 1/tau)+mass*gram
    denominator = 1+mass*g1*tau
    direction = sp.Matrix([1, -mass*g2*tau/denominator, 0])
    rank_update = beta/(1+mass*beta*(g0-mass*g2**2*tau/denominator))
    inverse = sp.diag(0, tau/denominator, tau/denominator)+rank_update*direction*direction.T
    assert (matrix*inverse-sp.eye(3)).applyfunc(sp.cancel).is_zero_matrix

    M0 = f*k*m/((2-f)*k+2*p*m)
    equal(S.subs(n, 0), M0)
    equal((v/S).subs(n, 0), sp.sqrt(2)/k)
    equal(eta.subs(n, 0), p*k*h/(k+h))
    equal((1/k-eta/k**2).subs(n, 0), f/k+p/(k+h))
    inverse_shear = (1/S-eta*v**2/(2*S**2)).subs(n, 0)
    equal(inverse_shear, 1/M0-p*(1/k-1/(k+h)))
    n0, t0 = vectors[1], vectors[0]
    assert n0*t0.T+t0*n0.T == sp.diag(1, -1)
    sample = {k: 1, m: 1, h: 1, f: Q(1, 2)}
    assert inverse_shear.subs(sample) == Q(19, 4)
    assert M0.subs(sample) == Q(1, 5)
    assert shifted_mean(1, 2, Q(1, 2), 1) == Q(7, 5)
    A, B, D, G = Q(18, 13), sp.sqrt(2)/13, Q(3, 13), Q(1, 5)
    assert A-B**2/D == Q(4, 3) and D-B**2/(A+G) == Q(23, 103)
    square_shear = 1/(sp.sqrt((Q(103, 23)+Q(3, 4))*(1/G+Q(3, 4)))-Q(3, 4))
    equal(square_shear, 4/(sp.sqrt(481)-3))
    assert square_shear > Q(4, 19)

    z, u, r = sp.symbols("z u r", positive=True)
    shifted_bulk = shifted_mean(k, k+h, z, m)
    shift_gain = shear_shift(2, shifted_bulk, m)-shear_shift(2, k, m)
    expected = 2*m**2*(k+m)*h*(1-z)/((k+2*m)*((k+2*m)*(k+m)+h*(k+m+m*z)))
    equal(shift_gain, expected)
    H, upper = [shifted_mean(k, k+h, f, s) for s in [0, m]]
    current = shifted_mean(k, k+h, f, u)
    v0 = k+f*h
    equal((upper-current)/(upper-H), (1-u/m)*v0/(v0+u))
    A, B, s = sp.symbols("A B s", positive=True)
    blend = shifted_mean(A, B, r, s)
    equal((B-blend)/(B-A), r*(B+s)/((1-r)*A+r*B+s))
    print("Two oblique normals give K=4/3 with every shear through 4/19 for half (1,1) and half (2,0).")
    print("The fluid shear excess at every bulk has matching linear bounds up to the upper endpoint.")
    print("Both ends of the full planar bulk-shift interval at each three-point statistic pass.")


if __name__ == "__main__":
    verify_higher_bulk_fluid()
