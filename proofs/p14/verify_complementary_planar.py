"""Equilibrium identities, annular cells and orthotropic shear endpoint checks."""

import sympy as sp

from verify_bounds import Q, shifted_mean


def verify_stopped_laminate():
    p1, p2, u1, u2, step = sp.symbols("p1 p2 u1 u2 step", real=True)
    d11, d12, d21, d22 = sp.symbols("d11 d12 d21 d22", real=True)
    pressure = sp.Matrix([p1, p2])
    increment = sp.Matrix([u1, u2])
    deviator = sp.Matrix([[d11, d12], [d21, d22]])
    direction = sp.Matrix([Q(3,5), Q(4,5)])
    child_pressure = pressure+step*increment
    child_deviator = deviator+step*increment*direction.T
    perpendicular = sp.Matrix([-child_pressure[1], child_pressure[0]])
    minors = perpendicular.T*child_deviator
    signed_square = (child_deviator-sp.eye(2)).norm()**2-child_pressure.dot(child_pressure)
    assert all(sp.Poly(entry, step).degree() <= 1 for entry in minors)
    assert sp.Poly(sp.expand(signed_square), step).degree() <= 1
    preceding = perpendicular.T*deviator-perpendicular.dot(pressure)*direction.T
    assert (minors-preceding).expand() == sp.zeros(1, 2)

    # The coefficients after the exit-probability and leaf-energy inequalities.
    radius = Q(1,4)
    exit_coefficient = (2+Q(16,3))/(radius*(1-2*radius))
    assert exit_coefficient == Q(176,3)
    assert 2/(1-radius)**2 == Q(32,9)
    bulk, eps, dual = sp.symbols("bulk eps dual", positive=True)
    coupling = bulk-eps/bulk
    assert sp.factor(1/eps+coupling*dual/eps-dual**2
                     -(bulk/eps-dual)*(dual+1/bulk)) == 0
    eta = sp.symbols("eta", positive=True)
    maximizing = (1+1/eta)/2
    extremum = (1+eta)/2
    assert sp.factor((extremum-maximizing)**2
                     -(eta**2-1)*maximizing*(1-maximizing)) == 0
    assert sp.simplify(2/(1+sp.sqrt(3))-(sp.sqrt(3)-1)) == 0


def verify_orthogonal_grains():
    xi, q, determinant = sp.symbols("xi q determinant", positive=True)
    d1, d2, c1, c2, p = sp.symbols("d1 d2 c1 c2 p", positive=True)
    d = 1/(p/d1+(1-p)/d2)
    c = d*(p*c1/d1+(1-p)*c2/d2)
    a = c**2/d+p*determinant/d1+(1-p)*determinant/d2
    assert sp.factor(a*d-c**2-determinant) == 0
    for outer_is_first in (True, False):
        if outer_is_first:
            f, q0, s = 1-xi/2, (1-xi)/2, 1-2*q
            inner_fraction = (1-f)/(1-q)
            inside, outside = s, -1
            assert sp.cancel(1-inner_fraction+inner_fraction*q-f) == 0
        else:
            f, q0, s = xi/2, (1+xi)/2, 2*q-1
            inner_fraction = f/q
            inside, outside = -s, 1
            assert sp.cancel(inner_fraction*q-f) == 0
        limiting = {d1: s**2, c1: inside, d2: 1, c2: outside, p: inner_fraction}
        normal = sp.factor(d.subs(limiting))
        ratio = sp.factor(c.subs(limiting)/normal)
        assert sp.factor(inner_fraction.subs(q,q0)-xi/(1+xi)) == 0
        assert sp.factor(normal.subs(q,q0)-xi) == 0
        assert sp.factor(ratio.subs(q,q0)) == 0
        assert sp.factor(ratio.diff(q).subs(q,q0)-2/xi) == 0

    eta, x = sp.symbols("eta x", positive=True)
    y = 2/((1+eta)*x+(eta-1)/x)
    maximizing_shear_squared = (eta-1)/(eta+1)
    crossing_squared = (3-eta)/(eta+1)
    assert sp.factor(y.diff(x).subs(x**2, maximizing_shear_squared)) == 0
    assert sp.factor((y**2).simplify().subs(x**2,maximizing_shear_squared)-1/(eta**2-1)) == 0
    assert sp.factor((y/x).simplify().subs(x**2,crossing_squared)-1) == 0
    r, shear = sp.symbols("r shear", positive=True)
    coarse_bulk = shifted_mean(r*x, r**2, p, 1)
    coarse_shear = shifted_mean(r*shear, 1, p, r**2/(r**2+2))
    assert sp.factor(sp.limit(coarse_bulk/r,r,0)-p*x) == 0
    assert sp.factor(sp.limit(coarse_shear/r,r,0)-shear/p) == 0
    balanced_squared = (2-(eta-1)*p**2)/(eta+1)
    assert sp.factor((y/(p**2*x)).simplify().subs(x**2,balanced_squared/p**2)-1) == 0
    assert sp.simplify(balanced_squared.subs({eta: sp.sqrt(3),p: Q(1,2)})
                       -(5*sp.sqrt(3)-6)/4) == 0
    base = 1/sp.sqrt(3)
    assert (1-Q(1,6))*Q(2,5)+Q(1,6) == Q(1,2)
    assert sp.simplify(base*(1-Q(1,6))/(1+Q(1,6))-5/(7*sp.sqrt(3))) == 0
    attained = base*(1+Q(1,18))/(1-Q(1,6))
    assert sp.simplify(attained-19/(15*sp.sqrt(3))) == 0 and attained**2 > Q(1,2)
    z = sp.symbols("z", positive=True)
    parent_bulk = 6*z*base/(5*base-z)
    output_bulk = 5*parent_bulk*base/(6*base+parent_bulk)
    output_shear = (6*base+parent_bulk*base/(parent_bulk+2*base))/5
    curve = 6*base/5*(1+z/(4*z+10*base))
    assert sp.factor(output_bulk-z) == sp.factor(output_shear-curve) == 0
    assert sp.simplify(curve.subs(z,base/2)-5*base/4) == 0 and (5*base/4)**2 > Q(1,2)


def verify_planar_comparison():
    e, x, y = sp.symbols("e x y", positive=True)
    t1 = 2*(1-e)/(5*e+3)
    t2 = -t1
    t3_squared = (2+t1)*(1/e+1-t2)
    t4 = 2-t2
    ceiling = e*(x*(e-1)+5*e+3)/(x*(3*e**2+9*e+4)+3*e**2+5*e)
    assert sp.factor(1/((t4-t2)/2+t3_squared/(2/x-t1))-ceiling) == 0
    assert sp.factor(ceiling.subs(x,e)-Q(1,3)) == 0
    assert sp.factor(ceiling.subs(x,1)-e/(e+2)) == 0
    r, f = sp.symbols("r f", positive=True)
    assert sp.limit((y/r)*ceiling.subs({e: r**2, x: r*y}),r,0) == Q(3,4)
    bulk_shift = f*(1-f)*(1-r**2)**2/(f*r**2+1-f-r*x)-((1-f)*r**2+f)
    shear_shift = f*(1-f)*(1-r**2)**2/(f+(1-f)*r**2-r*y)-(1-f+f*r**2)
    assert sp.factor(sp.limit(bulk_shift/r, r, 0)-x*f/(1-f)) == 0
    assert sp.factor(sp.limit(shear_shift/r, r, 0)-y*(1-f)/f) == 0
    assert sp.factor(shifted_mean(1,0,f,Q(1,3))-f/(4-3*f)) == 0


def verify_complementary_planar():
    h, v, w, p, x, y = sp.symbols("h v w p x y", real=True)
    first = sp.Matrix([[h+v, w], [w, h-v]])
    second = sp.Matrix([[p+x, y], [y, p-x]])
    quarter_turn = sp.Matrix([[0, -1], [1, 0]])
    product = (first*quarter_turn*second).expand()
    assert sp.expand(product.trace()/2-(w*x-v*y)) == 0
    assert sp.expand((product[0,0]-product[1,1])/2-(p*w-h*y)) == 0
    assert sp.expand((product[0,1]+product[1,0])/2-(h*x-p*v)) == 0
    wave = sp.Matrix([x, y])*sp.Matrix([x, y]).T
    assert (wave*quarter_turn*wave).expand() == sp.zeros(2)
    assert sp.expand(first.det()-h**2+v**2+w**2) == 0

    k, m, f, coverage = sp.symbols("k m f coverage", positive=True)
    theta = 1-f/coverage
    radius, core_area = sp.symbols("s theta", positive=True)
    assert sp.integrate(2/radius**3, (radius, sp.sqrt(core_area), 1)) == 1/core_area-1
    inverse_bulk = (1-coverage+coverage/theta)/k+coverage*(1/theta-1)/m
    assert sp.factor(inverse_bulk-1/k-(1/k+1/m)*coverage*f/(coverage-f)) == 0
    assert sp.factor(1/inverse_bulk.subs(coverage, 1)-shifted_mean(0,k,f,m)) == 0
    assert sp.limit(1/inverse_bulk, coverage, f, dir="+") == 0

    r, target = sp.symbols("r target", positive=True)
    coupling = target-1/target
    fraction = (1-coupling*r/(1-r**2))/2
    d, c = 1+r**2, coupling*r
    a = (4*r**2+c**2)/d
    compliance_shear = fraction+(1-fraction)/r**2
    assert sp.factor((1-2*fraction)*(1-r**2)-c) == 0
    assert sp.factor((2*r*target-c)**2-a*d) == 0
    assert sp.expand(2*r*target-c-r*(target+1/target)) == 0
    normal_inverse = sp.Matrix([[d, -c], [-c, a]])/(4*r**2)
    P = (d-2*c+a)/(4*r**2)
    Qn = (d+2*c+a)/(4*r**2)
    R = (d-a)/(4*r**2)
    assert sp.factor(normal_inverse.det()-1/(4*r**2)) == 0
    assert sp.factor(P*Qn-R**2-1/r**2) == 0
    assert sp.factor(Qn-P-c/r**2) == 0
    assert sp.limit(r**2*P, r, 0) == Q(1,4)
    assert sp.limit(r**2*compliance_shear, r, 0) == Q(1,2)
    assert sp.limit((1/P)/r, r, 0) == 0
    t, z, scaled = sp.symbols("t z scaled", real=True)
    change_basis = sp.Matrix([[0, 1, -sp.I], [0, 1, sp.I], [1, 0, 0], [1, 0, 0]])
    T = sp.diag((t+z)/2, (t-z)/2, -(t+z)/2, -(t-z)/2)
    assert (change_basis.H*T*change_basis).expand() == sp.Matrix([
        [-t, 0, 0], [0, t, -sp.I*z], [0, sp.I*z, t]])
    determinant = 1/r**2+c*t/r**2-t**2
    assert sp.factor(r**2*determinant.subs(t,scaled/r)-(target-scaled)*(scaled+1/target)) == 0
    reciprocal_height = ((1+sp.sqrt(3))*target+(sp.sqrt(3)-1)/target)/2
    assert sp.expand(2*reciprocal_height-coupling-sp.sqrt(3)*(target+1/target)) == 0
    square = sp.sqrt(2*sp.sqrt(3)-3)
    assert sp.simplify(square*reciprocal_height.subs(target,square)-1) == 0
    assert sp.simplify(sp.limit(target/reciprocal_height, target, sp.oo)-(sp.sqrt(3)-1)) == 0

    # The shear-translation boundary is a quadratic in t at fixed inverse shear.
    # Test an explicit finite-contrast rectangle with exact rational inequalities.
    half_case = {r: Q(1,10), target: 1}
    P0, S0 = [sp.factor(q.subs(half_case)) for q in (P, compliance_shear)]
    assert 1/P0 < Q("0.03811")
    g0, a0 = 1/S0, a.subs(half_case)
    floor = Q("0.02706")
    assert 2*floor > g0 and (2*floor-g0)**2 > g0*(g0+a0)
    ell = 1/Q("0.06471")
    test = sp.Poly((S0-t)*(100-t**2)-(P0+t)*(ell-t)**2, t)
    assert ell > 10 and test.degree() == 2 and test.LC() < 0 and test.discriminant() < 0
    # A feasible stress translation bounds the opposite side of the upper endpoint.
    ell = 1/Q("0.06472")
    assert ((S0-t)*(100-t**2)-(P0+t)*(ell-t)**2).subs(t,Q("5.15")) > 0
    assert sp.expand((h+w)**2+(v-p)**2-(h*h+v*v+p*p+w*w)-2*(h*w-v*p)) == 0
    verify_orthogonal_grains()
    verify_planar_comparison()
    verify_stopped_laminate()
    print("The annular branch, square-root constructions, and laminate stress identities are verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_complementary_planar()
