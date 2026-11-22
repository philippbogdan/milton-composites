"""Integer sign certificates for a family of graded spherical coatings."""

from fractions import Fraction as F
from itertools import product
from math import comb, floor, ceil, sqrt

import sympy as sp

# Coordinates h, beta, k of the boxes are integers in units of 1/M.
M = 10**8


def integer_polynomial(expression, variables):
    poly = sp.Poly(expression, *variables).clear_denoms()[1]
    return [(power, int(coef)) for power, coef in poly.terms()]


def positive(polynomial, box):
    """Prove p>0 by bounding the nonconstant terms of its centered expansion."""
    total_degree = max(sum(power) for power, _ in polynomial)
    expansion = {}
    for power, coefficient in polynomial:
        terms = {(): coefficient * (2*M)**(total_degree-sum(power))}
        for n,(lo,hi) in zip(power,box):
            # X = (lo+hi + (hi-lo)*Y)/(2M), with -1 <= Y <= 1.
            axis = [comb(n,j)*(lo+hi)**(n-j)*(hi-lo)**j for j in range(n+1)]
            terms = {prior+(j,): value*axis[j]
                     for prior,value in terms.items() for j in range(n+1) if axis[j]}
        for exponent,coefficient in terms.items():
            expansion[exponent] = expansion.get(exponent,0)+coefficient
    center = expansion.pop((0,)*len(box),0)
    return center > sum(abs(c) for c in expansion.values())


def polynomials():
    h,r,k = sp.symbols("h r k")
    w, ell = h-r,h-k
    n = (1-r)*w
    m = h*(1+h-3*r)/3
    aa = h**2-(2*r+1)*h-r**2+3*r
    bb = -5*h**3+(11*r+5)*h**2-(r**2+12*r)*h-r**3+3*r**2
    cc = 2*h**4-(4*r+2)*h**3+4*r*h**2
    p = aa*k**2+bb*k+cc + k*(k-r)*(m-n)
    a = (k-w)*(1-2*h)
    b = (1-r)*ell-a
    d = (k-r)*ell*(1-ell)-(k-ell)*b
    j = (1-k)*w
    v = 2*h**2-3*h*k-2*h-k*r+3*k
    g = (k-r)/(k-ell)
    zz = (ell*((1-r)*k-(1-g)*b/g)+(k-ell)*(1-h)*w)/k
    assert sp.cancel(p-k*(k-r)*(m-(r-w)*(a+zz-j)/(k-w)))==0
    # The smaller root has p_k<0. This determinant being positive proves
    # that d decreases with beta along the root, for fixed h.
    monotone = sp.diff(d,r)*sp.diff(p,k)-sp.diff(d,k)*sp.diff(p,r)
    terms = [p,-p,aa+m-n,b,monotone,j-a,v]

    h_target = 3*r-sp.Rational(3,4)
    pt = p.subs(h,h_target)
    dt = d.subs(h,h_target)
    quartic = 2304*r**4-5808*r**3+5384*r**2-2171*r+320
    cubic = 896*r**3-1408*r**2+680*r-93
    linear = (4*r-3)*(4*r-1)*(12*r-7)
    quadratic = 64*r**2-78*r+21
    assert sp.factor(sp.resultant(pt,dt,k)-3*linear*quadratic*cubic*quartic/1048576)==0
    low,high = sp.Rational(4053,10000),sp.Rational(405965,10**6)
    for q,number in [(quartic,1),(cubic,0),(quadratic,0),(linear,0)]:
        assert sp.Poly(q,r).count_roots(low,high)==number
    assert quartic.subs(r,low)>0>quartic.subs(r,sp.Rational(40531,10**5))
    test_r=sp.Rational(811,2000)
    klo,khi = sp.Rational(42313,10**5),sp.Rational(42314,10**5)
    assert pt.subs({r:test_r,k:klo})>0>pt.subs({r:test_r,k:khi})
    assert sp.Poly(dt.subs(r,test_r),k).count_roots(klo,khi)==0
    assert dt.subs({r:test_r,k:klo})>0
    # Verify b_2(h)<=r on the promised subinterval of this box.
    forward=lambda u:1-h-(1-u)*(h-u)/(2*u-h)
    direct_endpoint=2432*r**4-6096*r**3+5652*r**2-2295*r+342
    assert sp.cancel((forward(forward(r))-h).subs(h,h_target)
                     + direct_endpoint/((4*r-3)*(208*r**2-264*r+75)))==0
    assert sp.Poly(direct_endpoint,r).count_roots(low,high)==1
    assert direct_endpoint.subs(r,low)>0>direct_endpoint.subs(r,high)
    return [integer_polynomial(q,(h,r,k)) for q in terms]


def inverse_t_lower(h, goal):
    a,b = h/2,h
    for _ in range(35):
        c = (a+b)/2
        tc = 1-h - (1-c)*(h-c)/(2*c-h)
        if tc < goal:
            a = c
        else:
            b = c
    return a


def root_estimate(h,r):
    # Used only to propose a bracket. Both signs at that bracket are certified
    # by the integer polynomial checks, and the leading coefficient is positive.
    w=h-r
    correction=h*(1+h-3*r)/3-(1-r)*w
    aa=h*h-(2*r+1)*h-r*r+3*r+correction
    bb=-5*h**3+(11*r+5)*h*h-(r*r+12*r)*h-r**3+3*r*r-r*correction
    cc=2*h**4-(4*r+2)*h**3+4*r*h*h
    return (-bb-sqrt(bb*bb-4*aa*cc))/(2*aa)


def main():
    tests=polynomials()
    # 4053/10000 <= target <= 405965/10^6. At the last endpoint the
    # interval between the core's beta and the target can be empty.
    h_left,h_right = 46590000,46789500
    passed=0
    def check(hlo,hhi,lo,hi):
        nonlocal passed
        try:
            estimates=[root_estimate(h/M,r/M)*M for h,r in product((hlo,hhi),(lo,hi))]
        except ValueError:
            return False
        # Allow variation inside the box before proving the signs.
        padding=max(20, (hhi-hlo+hi-lo)//3)
        kl=floor(min(estimates))-padding
        kh=ceil(max(estimates))+padding
        base=((hlo,hhi),(lo,hi))
        bracket=(kl,kh)
        good = (0 < hlo-kh and hhi-kl < hlo-hi and hhi-lo < lo
                and hi < kl and kh<hlo and 2*hhi<M)
        if good:
            good = positive(tests[0],base+((kl,kl),)) and positive(tests[1],base+((kh,kh),))
        if good:
            good = all(positive(p,base+(bracket,)) for p in tests[2:])
        if good:
            passed+=1
            return True
        # Split beta here. For a very narrow unsuccessful beta box ask the
        # caller to split h, so that it can also improve the bound on the core.
        if hi-lo<=max(2,(hhi-hlo)//2):
            return False
        mid=(lo+hi)//2
        return check(hlo,hhi,lo,mid) and check(hlo,hhi,mid,hi)

    def slab(hlo,hhi):
        h=F(hlo,M)
        # b_2(h) increases in h. Both calls return rigorous lower bounds.
        lower=floor(M*inverse_t_lower(h,inverse_t_lower(h,h)))
        upper=ceil((F(hhi,M)+F(3,4))*M/3)
        if lower >= upper:
            return
        if check(hlo,hhi,lower,upper):
            return
        if hhi-hlo<=1:
            raise AssertionError(("could not certify shell",hlo,hhi,lower,upper))
        mid=(hlo+hhi)//2
        slab(hlo,mid)
        slab(mid,hhi)
    slab(h_left,h_right)
    print("Graded spheres: root brackets, share bounds, monotonicity and the algebraic endpoint verified.")
    print(f"Verified {passed} polynomial boxes covering the core-to-boundary paths.")


if __name__=="__main__":
    main()
