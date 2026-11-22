"""Algebra of the fixed-size fiber slices and the two spatial shear boundaries."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def same(first, second):
    assert sp.cancel(first-second) == 0


def verify_slices():
    # Use a square strong fiber of side 1/2 on the unit transverse cell.
    # Flatten each component of the affine displacement on its middle half.
    x, y = sp.symbols("x y")
    v = sp.Matrix([x, y])
    mean, norm = sp.zeros(2, 1), 0
    for dx in [0, 2]:
        for dy in [0, 2]:
            gradient = sp.Matrix([dx*x, dy*y])
            mean += gradient/4
            norm += gradient.dot(gradient)/4
    assert mean == v
    same(norm, 2*v.dot(v))
    p = sp.Matrix([0, 0, 1])
    fine_stress = 4*p*p.T
    assert fine_stress/4 == p*p.T
    assert fine_stress[:, :2] == sp.zeros(3, 2)
    volume, inside, fraction = sp.symbols("v i f", positive=True)
    remaining = (fraction-inside)/(1-volume)
    same(inside+(1-volume)*remaining, fraction)


def verify_bounds_and_interpolation():
    f, eps, k, m, l, n, u = sp.symbols("f eps k m l n u", positive=True)
    phi = 1-f
    beta = Q(4, 3)
    K = shifted_mean(k, eps*l, f, beta*u)
    same(sp.diff(K, u), beta*f*phi*(k-eps*l)**2/(phi*k+f*eps*l+beta*u)**2)
    for end in [eps*n, m]:
        delta = (beta*f*phi*(k-eps*l)**2*(u-end)/
                 ((phi*k+f*eps*l+beta*u)*(phi*k+f*eps*l+beta*end)))
        same(K-K.subs(u, end), delta)
    min_bulk, max_bulk = [K.subs(u, end).subs({f: Q(1, 2), k: 1, l: 1, m: 1, n: 1})
                          for end in [eps*n, m]]
    same(min_bulk, 2*eps*(5+2*eps)/(3+11*eps))
    same(max_bulk, 2*(2+5*eps)/(11+3*eps))
    A, B, r, s = sp.symbols("A B r s", positive=True)
    mixture = shifted_mean(A, B, r, s)
    denominator = (1-r)*A+r*B+s
    same(mixture, (A*B+s*(r*A+(1-r)*B))/denominator)
    same(mixture-B, r*(A-B)*(B+s)/denominator)
    # The displaced shear in the strong-shear, easy-dilation material has
    # a strictly positive large-shear ratio even when its bulk tends to zero.
    same(shear_shift(3, k, m)-2*m/3, 5*k*m/(6*(k+2*m)))
    same(shear_shift(3, eps*k, eps*m), eps*shear_shift(3, k, m))
    # Scaling the two phases and switching the fraction transports the entire
    # bulk interval, so the finite-rigid conclusions use the same exact bulk.
    t = sp.Symbol("t", positive=True)
    for shift in [beta*n/t, beta*m]:
        same(t*shifted_mean(k, l/t, f, shift), shifted_mean(l, t*k, phi, t*shift))
    gap = sp.Symbol("g", nonnegative=True)
    same(t*(eps/(eps+gap/t)).subs(eps, 1/t), t/(1+gap))


def verify_independent_weak_moduli():
    # The Fourier correction is equilibrated and has a prescribed trace.
    normal = sp.Matrix([1, 2, 2])/3
    projection = (sp.eye(3)-normal*normal.T)/2
    assert projection*normal == sp.zeros(3, 1)
    assert sp.trace(projection) == 1
    assert sp.trace(projection**2) == Q(1, 2)
    assert sp.trace((projection-sp.eye(3)/3)**2) == Q(1, 6)
    l, delta, m, f = sp.symbols("l delta m f", positive=True)
    phi = 1-f
    A = delta+f*(m-delta)/(1+2*phi*(m-delta)/(3*l+4*delta))
    same(A-delta, f*(m-delta)*(3*l+4*delta)/(3*l+4*delta+2*phi*(m-delta)))
    same(sp.limit(A.subs(l, 0)/delta, delta, 0), (1+f)/phi)
    same(sp.limit(A, delta, 0), 3*f*m*l/(3*l+2*phi*m))


def verify_spatial_comparison():
    r = sp.Symbol("r", positive=True)
    weak_bulk, weak_shear = r**4, r**2
    u, z = 1-2*r, 1-r
    f = Q(1, 2)
    maximum = shifted_mean(1, weak_bulk, f, Q(4, 3))
    prescribed = shifted_mean(1, weak_bulk, f, 4*u/3)
    same(sp.limit((maximum-prescribed)/r, r, 0), Q(24, 121))
    p = z+(1-z)/weak_bulk
    q = z+(1-z)/weak_shear
    e = 1/weak_shear
    comparison_shift = (8*(6*q+7*p)+15*e)/(2*((21*q+2*p)*e+40*q*p))
    comparison = shifted_mean(1, weak_shear, f, comparison_shift)
    same(sp.limit(comparison_shift/weak_shear, r, 0), 14)
    same(sp.limit(comparison/weak_shear, r, 0), 16)
    bulk_mean = z+(1-z)*weak_bulk
    shear_mean = z+(1-z)*weak_shear
    upper_shift = (8*(6*bulk_mean+7*shear_mean)+15*shear_mean*bulk_mean) / (
        2*(21*bulk_mean+2*shear_mean+40))
    upper = shifted_mean(1, weak_shear, f, upper_shift)
    same(sp.limit(upper, r, 0), Q(17, 52))
    assert (sp.sqrt(Q(26, 5))+sp.sqrt(Q(6, 5)))**2 < 12
    assert (sp.sqrt(Q(14, 5))+sp.sqrt(Q(2, 5)))**2 < 6
    sample = {r: Q(1, 1000)}
    assert (1/q).subs(sample) < u.subs(sample) < (z+(1-z)*weak_shear).subs(sample)
    new_floor = 1/(12+12/(r*(1-r**2)))
    assert new_floor.subs(sample) > Q(1, 13000)
    assert comparison.subs(sample) < Q(1, 60000)


def verify_high_contrast_sections():
    verify_slices()
    verify_bounds_and_interpolation()
    verify_independent_weak_moduli()
    verify_spatial_comparison()
    print("Transverse fiber slips, axial tractions, exact bulk shifts and both boundary interpolations pass.")
    print("Scaling transfers both conditional shear estimates to a finite phase and a growing rigid phase.")
    print("A trace-free weak-phase correction and the minimum-bulk grain cover independent weak moduli.")
    print("At r=1/1000 the spatial shear floor exceeds 1/13000 and the comparison permits less than 1/60000.")


if __name__ == "__main__":
    verify_high_contrast_sections()
