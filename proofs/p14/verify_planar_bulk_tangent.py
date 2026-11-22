"""Planar three-load norm and a laminate attaining the shear slope."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def equal(first, second):
    assert sp.cancel(first-second) == 0


def verify_planar_bulk_tangent():
    k, m, l, n, f = sp.symbols("k m l n f", positive=True)
    phi = 1-f
    K = sp.factor(shifted_mean(k, l, f, m))
    M = sp.factor(shifted_mean(m, n, f, shear_shift(2, k, m)))
    b, r = k/(k+m), n/(m-n)
    c = 1/(f*b/2+r)
    equal((1+phi*c)/(2*m), 1/(2*M))
    delta = 1/k-1/l
    jump = sp.factor(delta/(f/l+phi/k+1/m))
    equal((1+f*jump)/l-(1-phi*jump)/k, -jump/m)
    equal(f*(1-phi*jump)/k+phi*(1+f*jump)/l, 1/K)

    w, A, j, rho = sp.symbols("w A j rho", positive=True)
    d2 = Q(1, 2)
    z, Nt = j-d2*A, A+2*rho*w
    w_l = A+d2*A**2/z
    v2 = sp.factor((z+d2*A**2/Nt)/(w_l+rho*w))
    equal(v2*Nt-z, z*rho*w/(w_l+rho*w))
    # The off-diagonal entry squared contains only v^2 and gamma*v.
    gamma_times_v = -z/Nt
    axial = d2*A+(A+rho*w)*v2
    scalar = sp.factor(d2*A+Nt*gamma_times_v**2/v2)
    cross2 = sp.factor(d2*A**2*(gamma_times_v+v2)**2/v2)
    equal(sp.factor(j-axial)*sp.factor(j-scalar), cross2)
    equal(v2.subs(rho, 0), z/A)
    equal(axial.subs(rho, 0), j)
    equal(scalar.subs(rho, 0), j)
    v2_actual = sp.factor(v2.subs({w: 2*m, A: 2*m*b, j: 1/delta, rho: r}))
    tau = sp.factor((c*b/(2*jump))**2/v2_actual)

    t, h, L = n-m, l-k, k+m
    P = sp.Matrix([[1/(2*h)+1/(2*L), 1/(2*L)],
                   [1/(2*L), 1/(2*t)+1/(2*L)]]).inv().applyfunc(sp.factor)
    x = sp.Symbol("x")
    objective = P[0, 0]+2*x*P[0, 1]+x**2*(P[1, 1]+2*m*t/n)
    curvature = sp.factor(sp.diff(objective, x, 2)/2)
    equal(curvature, 2*t*(l*m+l*n+2*m*n)/(n*(l+n)))
    gain = sp.factor(P[0, 0]-P[0, 1]**2/curvature)
    equal(gain, 2*(l-k)*(k*m+k*n+2*m*n)/(l*m+l*n+2*m*n))
    equal(gain.subs(n, 0), P[0, 0].subs(n, 0))
    outer_ratio = sp.factor((M-m)/(K-k))**2
    slope = sp.factor(outer_ratio*gain/(-2*P[1, 1]))
    equal(slope, outer_ratio*(l-k)*(l+n)*(k*m+k*n+2*m*n)/
          (2*(l+m)*(m-n)*(l*m+l*n+2*m*n)))
    equal(tau, sp.factor((K/M)**2*slope))

    half = {f: Q(1, 2), k: 1, m: 1, l: 2, n: 0}
    assert K.subs(half) == Q(7, 5) and M.subs(half) == Q(1, 5)
    assert slope.subs(half) == Q(2, 3)
    B, shift = Q(1), Q(1, 3)
    shifted_slope = slope.subs(half)*((K.subs(half)+B)/(M.subs(half)+shift))**2
    assert shifted_slope == Q(27, 2)
    assert 1/(1/(M.subs(half)+shift)-shifted_slope*(1/(Q(4, 3)+B)-1/(K.subs(half)+B)))-shift == Q(1, 4)
    gap = Q(3, 4)-1/K.subs(half)
    assert 1/(1/M.subs(half)-tau.subs(half)*gap*(1-4*gap)) == Q(1, 4)
    finite = {f: Q(1, 2), k: 1, m: 2, l: 2, n: 1}
    print(f"Half (1,2) and (2,1) have the exact upper inward shear slope {slope.subs(finite)}.")
    print("The planar three-load supporting line agrees identically with the two-variant shear slope.")


if __name__ == "__main__":
    verify_planar_bulk_tangent()
