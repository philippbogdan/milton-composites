"""Exact double-curl trial and coating checks for the spatial maximum-bulk edge."""

import sympy as sp

from verify_bounds import LOADS, Q, shifted_mean
from verify_near_shear import matrix_pair, shear_shift


def same(first, second):
    assert sp.cancel(first - second) == 0


def check_stress_map():
    q, r, p, v, w = sp.symbols("q r p v w")
    traceless = sp.Matrix([[q, p, v], [p, r, w], [v, w, -q-r]])
    chi = sp.Symbol("chi")
    hessian = traceless + (chi/3)*sp.eye(3)
    squared_norm, trace = 0, 0
    # Build the alternating-tensor contraction independently of its invariant form.
    terms = [[(i, j, sp.LeviCivita(a, i, j)) for i in range(3) for j in range(3)
              if sp.LeviCivita(a, i, j)] for a in range(3)]

    def double_curl(h, stress):
        return sp.Matrix(3, 3, lambda a, b: sum(
            sign*other*h[i, k]*stress[j, l]
            for i, j, sign in terms[a] for k, l, other in terms[b]))

    normal = sp.Matrix(sp.symbols("n1:4"))
    for load in LOADS:
        trial = -3*double_curl(hessian, load)
        contraction = (traceless*load).trace()
        operator = (traceless*load+load*traceless)/2 - contraction*sp.eye(3)/3
        expected = chi*load + contraction*sp.eye(3)-6*operator
        assert (trial-expected).applyfunc(sp.expand) == sp.zeros(3)
        assert (double_curl(normal*normal.T, load)*normal).applyfunc(sp.expand) == sp.zeros(3, 1)
        norm = (load*load).trace()
        squared_norm += (operator**2).trace()/norm
        trace += (load*operator).trace()/norm
    same(squared_norm, 7*(traceless**2).trace()/12)
    same(trace, 0)


def check_optimized_floor():
    f, m, delta, shift, t = sp.symbols("f m delta Z t", positive=True)
    objective = (f/m*(1+(1-f)*t)**2 + (1-f)/delta*(1-f*t)**2
                 + f*(1-f)*shift*t**2)
    best = (1/delta-1/m)/((1-f)/m+f/delta+shift)
    same(sp.diff(objective, t).subs(t, best), 0)
    same(objective.subs(t, best), shifted_mean(1/m, 1/delta, f, shift))
    same(1/shifted_mean(1/m, 1/delta, f, shift), shifted_mean(m, delta, f, 1/shift))
    assert shifted_mean(1, 0, Q(1, 2), Q(15, 46)) == Q(15, 76)
    k, l, b = sp.symbols("k l b", positive=True)
    upper = shifted_mean(k, l, f, b)
    loss = b*f**2*(b+l)*(k-l)**2/(l*((1-f)*k+f*l+b)**2)
    same(upper**2/l-upper-f*sp.diff(upper, f), loss)
    example = {k: 1, l: Q(1, 2), b: Q(4, 3), f: Q(1, 2)}
    floor_product = 5*b*f**2*(k-l)**2/(14*((1-f)*k+f*l+b)**2)
    assert floor_product.subs(example) == Q(6, 875)
    assert (5*loss/2).subs(example) == Q(22, 125)
    weak_product = 15*b*f**2*k**2/(4*((1-f)*k+b)**2*(1+Q(21, 2)))
    assert weak_product.subs(example) == Q(90, 2783)


def check_coatings():
    f, k, l, m = Q(1, 2), Q(1), Q(1, 2), Q(1)
    r, t = sp.symbols("r t", positive=True)
    delta = r**2
    solid, fluid = (k, m), (l, delta)
    upper_bulk = shifted_mean(k, l, f, 4*m/3)
    core = matrix_pair(3, solid, fluid, 1-f/(1-r))
    bulk, shear = (sp.cancel(x) for x in matrix_pair(3, fluid, core, 1-r))
    assert sp.cancel((upper_bulk-bulk)/r).subs(r, 0) == Q(44, 625)
    assert sp.cancel(shear/r).subs(r, 0) == Q(5, 2)
    g = 1-(1-f)*t
    core = matrix_pair(3, solid, fluid, 1-g)
    actual = matrix_pair(3, fluid, core, f/g)
    for value, (first, second, shift1, shift2) in zip(actual, [
        (k, l, 4*m/3, 4*delta/3),
        (m, delta, shear_shift(3, k, m), shear_shift(3, l, delta)),
    ]):
        shift = 1/((1-t)/(second+shift2)+t/(second+shift1))-second
        same(value, shifted_mean(first, second, f, shift))


def check_rigid_edge():
    x, y, p, q = sp.symbols("x y p q")
    first, second = sp.Matrix([[x, y], [y, -x]]), sp.Matrix([[p, q], [q, -p]])
    product = (first*second+second*first)/2
    assert product == product.trace()*sp.eye(2)/2
    f, k, l, m, t, u, w, n = sp.symbols("f k l m t u w n", positive=True)
    phi = 1-f
    trial = f*m*(1+phi*u)**2 + phi*t*n*(1-f*u)**2 + f*phi*u**2*w
    best = (t*n-m)/(phi*m+f*t*n+w)
    same(sp.diff(trial, u).subs(u, best), 0)
    same(trial.subs(u, best), shifted_mean(m, t*n, f, w))
    for dimension, shift, endpoint, product_constant in [
        (2, k/2, Q(5, 2), Q(2)), (3, (6*k+7*m)/10, Q(33, 10), Q(40, 39)),
    ]:
        beta = Q(2*(dimension-1), dimension)
        bulk = shifted_mean(k, t*l, f, beta*u)
        same(sp.limit(sp.diff(bulk, u).subs(u, m), t, sp.oo), beta*phi/f)
        same(sp.limit(shifted_mean(m, t*n, f, shift), t, sp.oo), (m+phi*shift)/f)
        assert ((m+phi*shift)/f).subs({k: 1, m: 1, f: Q(1, 2)}) == endpoint
        assert (beta*m/shift).subs({k: 1, m: 1}) == product_constant


def check_comparison():
    k, m, p, q, e, z, h = sp.symbols("k m p q e z h", positive=True)
    lower = (8*(6*q+7*p)+15*e)/(2*((21*q+2*p)*e+40*q*p))
    same(lower-15/(2*(21*q+2*p)), 56*(3*q+p)**2/((21*q+2*p)*((21*q+2*p)*e+40*q*p)))
    upper = (8*m*(6*p+7*q)+15*p*q)/(2*(21*p+2*q+40*m))
    same((6*p+7*q)/10-upper, 14*(3*p+q)**2/(10*(21*p+2*q+40*m)))
    mean_k, mean_m = k+(1-z)*h, z*m
    fluid_upper = upper.subs({p: mean_k, q: mean_m})
    threshold_term = (3*k+8*m)**2-42*m*h
    numerator = 5*m*(1-z)*(threshold_term + 9*h*(k+2*m)*(1-z))
    denominator = 6*(k+2*m)*(21*mean_k+2*mean_m+40*m)
    same(shear_shift(3, k, m)-fluid_upper, numerator/denominator)
    same(sp.solve(threshold_term.subs(k, 0), h)[0], 32*m/21)


def verify_spatial_maximum_bulk():
    check_stress_map()
    check_optimized_floor()
    check_coatings()
    check_rigid_edge()
    check_comparison()
    print("Double-curl equilibrium and all five shear trials pass; the exact-edge limiting floor is 15/76.")
    print("The sharp square-root corner rate has certified product constants 6/875 (fluid) and 90/2783 (void).")
    print("The rigid-approximation shear ceilings on the exact minimum-bulk edge tend to 5/2 and 33/10.")
    print("The spatial fluid comparison closes the entire complementary rectangle for l <= 32m/21.")


if __name__ == "__main__":
    verify_spatial_maximum_bulk()
