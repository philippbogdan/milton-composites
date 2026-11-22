"""Polynomial identities for the all-depth planar harmonic-curve obstruction."""

import sympy as sp

from finite_staircase_sections import necessary_interval, shifted
from fractions import Fraction as F


def checks():
    x, h, p, z, B, c, b, t = sp.symbols("x h p z B c b t", real=True)
    u, w, v, d, q = sp.symbols("u w v d q", complex=True)
    I = sp.I
    scalar = x*h - (u*sp.conjugate(v) + sp.conjugate(u)*v)/2
    spin = ((sp.conjugate(v) + I*z*sp.conjugate(u))*(d + I*(B-z)*w)
            - h*(v-I*z*u) - 2*I*z*B*x*(v+I*(1-z)*u)
            + I*(B+z-2*z*B)*(1-x)*(v-I*z*u))

    def evaluate(poly, values):
        return poly.subs(dict(zip((x,u,w,h,v,d), values)), simultaneous=True).expand()

    def zero(value):
        assert sp.factor(value.subs(sp.conjugate(q),1/q)) == 0

    for poly in (scalar,spin):
        zero(evaluate(poly,(0,u,w,h,I*z*u,d)))
        zero(evaluate(poly,(1,u,w,0,-I*(1-z)*u,-I*(B-z)*w)))
        line = evaluate(poly,(x+t*c,u+t*c*q,w+t*c*q**2,
                              h+t*b,v+t*b*q,d+t*b*q**2))
        zero(line.coeff(t,2))

    point = (p+t*c,t*c*q,t*c*q**2,t*b,t*b*q,t*b*q**2)
    zero(evaluate(scalar,point)-t*p*b)
    ds = evaluate(spin,point).coeff(t)/q
    gc = z*(B*(1+p)-(2*B-1+p)*z)
    gb = (B+z-2*z*B)*(1-p)-2*z*B*p
    zero(ds-gc*c-I*gb*b)
    z0 = B*(1+p)/(2*B-1+p)
    zero(gc.subs(z,z0))
    zero(1-z0-(1-p)*(B-1)/(2*B-1+p))
    C = (x-p)*u-sp.conjugate(u)*w
    L = (x-p)**2-w*sp.conjugate(w)
    reduction = evaluate(spin,(x,u,w,0,0,0))-z*(B-z)*C
    zero(reduction.subs(z,z0))
    for poly in (C,L,x*x-u*sp.conjugate(u)):
        line = evaluate(poly,(x+t*c,u+t*c*q,w+t*c*q**2,h,v,d))
        zero(line.coeff(t,2))
    child = (x+c,u+c*q,w+c*q**2,h,v,d)
    dC = evaluate(C,child)-C
    zero(evaluate(L,child)-L-sp.conjugate(q)*dC-q*sp.conjugate(dC))

    # Barycentric resplitting at exact contacts preserves the original leaves.
    left, center, right = sp.symbols("left center right", real=True)
    w_left = (right-center)/(right-left)
    zero(w_left*left+(1-w_left)*right-center)
    r = p/4
    zero(p**2-2*r*p-p**2/2)
    zero(x**2-(x-r)**2-(2*r*x-r**2))

    half = sp.Rational(1,2)
    exceptional = z0.subs({p:half,B:3})
    assert exceptional == sp.Rational(9,11)
    X = shifted(exceptional,1,2,0)
    assert X == sp.Rational(11,10) and shifted(half,1,2,X)==sp.Rational(73,52)
    for target,share in ((sp.Rational(197,140),sp.Rational(21,31)),
                         (sp.Rational(24,17),half)):
        assert shifted(half,1,2,shifted(share,1,2,0)) == target
        assert gc.subs({p:half,B:3,z:share}) != 0
    prob = F(1,2)
    assert necessary_interval(2,(1,1),(2,2),prob,F(73,52)) == (F(2333,1709),F(48,35))
    electrical_share = F(2,11)
    assert shifted(prob,4,1,shifted(electrical_share,4,1,4)) == F(608,317)
    # Complementary fourth share divided by (1-z) is increasing in z.
    rho = sp.Symbol("rho", positive=True)
    J = 1/rho
    comp = (J+1)*(x-1)*v+h*(v-u)-sp.conjugate(v)*(d+J*w)
    zero(evaluate(comp,(0,u,w,0,0,d)))
    zero(evaluate(comp,(1,u,w,h,u,-J*w)))
    line = evaluate(comp,(x+t*c,u+t*c*q,w+t*c*q**2,
                          h+t*b,v+t*b*q,d+t*b*q**2))
    zero(line.coeff(t,2))
    root = evaluate(comp,(p+t*c,t*c*q,t*c*q**2,p*z+t*b,t*b*q,t*b*q**2))
    zero(root-t*q*(((J+1)*(p-1)+p*z)*b-p*z*c))
    slope = p*z/((J+1)*(p-1)+p*z)
    assert slope.subs({p:half,z:sp.Rational(20,83),rho:sp.Rational(2,5)}) == -sp.Rational(40,541)
    ratio = rho**2*z/(1+(2*rho+rho**2)*z)
    zero(ratio.subs(z,1)-(rho/(1+rho))**2)
    zero(ratio.diff(z)-rho**2/(1+(2*rho+rho**2)*z)**2)
    share = F(255,256)
    rho = F(2,5)
    bound_sq = 4*(9+prob*(1-prob))*(1+rho/(1+rho))**2*(1-share)
    assert 1-prob-2*(1-share)>0 and bound_sq < (1-prob-2*(1-share))**2
    bulk = shifted(prob,2,1,shifted(share,2,1,2))
    assert bulk == F(7678,5375)
    assert necessary_interval(2,(1,1),(2,2),prob,bulk)[0] == F(3942,2867)
    print("Both terminal wells and every rank-one increment verified.")
    print("Critical share 9/11, bulk 73/52: stopped-transform and polynomial identities verified.")
    print("Complementary exclusion from bulk 7678/5375 to 10/7 verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checks()
