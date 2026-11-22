"""Verify the direct quarter band, its two matched coefficients, and propagated examples."""

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import sympy as sp
from sympy import QQ

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_band as lib


def coefficients(h, r):
    aa = h**2-(2*r+1)*h-r**2+3*r
    bb = -5*h**3+(11*r+5)*h**2-(r**2+12*r)*h-r**3+3*r**2
    cc = 2*h**4-(4*r+2)*h**3+4*r*h**2
    return aa, bb, cc


def proof_checks():
    r, k, z = sp.symbols("r k z")
    h = 3*r-sp.Rational(3,4)
    t, w, ell = 1-h, h-r, h-k
    a = (k-w)*(t-h)
    b = (1-r)*ell-a
    g = (k-r)/(k-ell)
    j = (1-k)*w
    high = (ell*((1-r)*k-(1-g)*b/g)+(k-ell)*t*w)/k
    mu = (r-w)/(k-w)
    v = 2*h**2-3*h*k-2*h-k*r+3*k
    aa, bb, cc = coefficients(h,r)
    poly = sp.expand(128*(aa*k**2+bb*k+cc))
    assert sp.cancel(poly-128*k*(k-r)*((1-r)*w-mu*(a+high-j))) == 0
    assert sp.cancel(high-j-ell*(k-w)*v/(k*(k-r))) == 0
    assert sp.cancel(mu*(1-k)*w+(1-mu)*w*(1-w)-(1-r)*w) == 0
    s_poly = 2432*r**4-6096*r**3+5652*r**2-2295*r+342
    r_poly = 736*r**3-1084*r**2+474*r-63
    j_poly = 1024*r**3-1424*r**2+564*r-63
    avoid = 64*r**2-78*r+21
    assert sp.expand(poly.subs(k,r)-(4*r-3)*(8*r-3)*avoid) == 0
    guards = b, (k-r)*ell*(1-ell)-(k-ell)*b, j-a, v
    extras = {sp.Poly(q,r).monic() for q in (4*r-1,4*r-3,12*r-7,avoid)}
    for guard, factor in zip(guards, (r_poly,s_poly,j_poly,1)):
        remainder = sp.Poly(sp.cancel(sp.resultant(poly,guard,k)/factor), r)
        assert {q.monic() for q,_ in sp.factor_list(remainder)[1]} <= extras

    def signs(poly, variable, left, right):
        n = sp.degree(poly,variable)
        transformed = sp.cancel((1+z)**n*poly.subs(variable,(left+right*z)/(1+z)))
        return tuple(sp.sign(a) for a in sp.Poly(transformed,z).all_coeffs()[::-1])

    lower, upper = sp.Rational(4059,10000), sp.Rational(40642,100000)
    for p, expected in [(poly.subs(k,sp.Rational(87,200)),(-1,)*5),
                        (s_poly,(1,-1,-1,-1,-1)), (r_poly,(1,1,1,-1)),
                        (j_poly,(-1,)*4), (avoid,(-1,)*3)]:
        assert signs(p,r,lower,upper)==expected
    sample = sp.Rational(203,500)
    left,right = sp.Rational(42552,100000),sp.Rational(42553,100000)
    assert s_poly.subs(r,sample)<0<r_poly.subs(r,sample)
    assert poly.subs({r:sample,k:left})>0>poly.subs({r:sample,k:right})
    assert all(all(x==1 for x in signs(q.subs(r,sample),k,left,right)) for q in guards)
    print("Matching, resultants, endpoint isolation and share signs verified.")


def check_missed_propagation():
    # This concerns coverage by this specific upper-ply construction.
    r = QQ(407,1000)
    h = 3*r-QQ(3,4)
    stages = []
    while r < h:
        aa,bb,cc = coefficients(h,r)
        disc = bb**2-4*aa*cc
        if disc < 0:
            stages.append(("no real roots",))
        else:
            field,radical=lib.positive_root_field(disc)
            hh,rr,aa,bb=(field.convert(v,QQ) for v in (h,r,aa,bb))
            failures=[]
            for k in ((-bb-radical)/(2*aa),(-bb+radical)/(2*aa)):
                ell,w=hh-k,hh-rr
                b=(1-rr)*ell-(k-w)*(1-2*hh)
                d=(k-rr)*ell*(1-ell)-(k-ell)*b
                sign=lambda v:lib.coefficient_sign(v,field,disc)
                if sign(k-rr)<=0 or sign(ell)<=0:
                    failures.append("pole")
                elif sign(b)<0:
                    failures.append("negative split")
                elif sign(d)<0:
                    failures.append("split above one")
                else:
                    raise AssertionError("Unexpected candidate for the missed pole.")
            stages.append(tuple(failures))
        r = 1-h-(1-r)*(h-r)/(2*r-h)
    assert stages==[("no real roots",),("split above one","negative split"),("pole","pole")]
    print("At u=407/1000 neither branch of the seed equation works at any eligible ancestor.")


def geometry(target, steps):
    initial = QQ(target.numerator,target.denominator)
    h = 3*initial-QQ(3,4)
    path = [initial]
    for _ in range(steps):
        a = path[-1]
        if not h < 2*a or not a < h < QQ(1,2):
            raise ValueError("Target is outside the propagation range.")
        k = 1-h-(1-a)*(h-a)/(2*a-h)
        if not a < k < h:
            raise ValueError("The required starting pole is outside the propagation range.")
        path.append(k)
    r = path[-1]
    if not 0 < h < QQ(1,2) or not h/2 < r < h:
        raise ValueError("The seed is outside the pole range.")
    aa,bb,cc = coefficients(h,r)
    rad = bb**2-4*aa*cc
    if rad < 0:
        raise ValueError("The seed matching equation has no real roots.")
    field, radical = lib.positive_root_field(rad)
    to_field = lambda x: field.convert(x,QQ)
    aa,bb,h = map(to_field,(aa,bb,h))
    path = list(map(to_field,path))
    r = path[-1]
    one = field.one
    k = (-bb-radical)/(2*aa)
    t,w,ell = one-h,h-r,h-k
    sign = lambda x: lib.coefficient_sign(x,field,rad)
    if not all(sign(x)>0 for x in (ell,w-ell,r-w,k-r)):
        raise ValueError("The seed does not have the required pole ordering.")
    g = (k-r)/(k-ell)
    a = (k-w)*(t-h)
    e = ((one-r)*ell-a)/g
    j = (one-k)*w
    high = (ell*((one-r)*k-(one-g)*e)+(k-ell)*t*w)/k
    sigma = (k-r)/(k-w)
    if sign(high-j)<=0 or sign(j-a)<=0:
        raise ValueError("The orientation match is outside its range.")
    x,y,z = range(3)
    turn = lib.exchange

    def stack(axis,*plies):
        assert sum((s for s,_ in plies),field.zero)==one
        if any(sign(s)<0 for s,_ in plies):
            raise ValueError("A laminate share is negative.")
        return lib.Stack(axis,tuple((s,p) for s,p in plies if s))

    def mix(axis,s,b,c):
        return stack(axis,(s,b),(one-s,c))

    def simple(axis,c):
        return mix(axis,c,"P1","P2")

    inner = stack(y,(ell/h,simple(z,t)),(k*(t-h)/(h*t),simple(x,t)),(k/t,"P2"))
    kz = mix(x,(r-ell)/k,inner,simple(z,t))
    first = mix(z,e/(ell*(one-ell)),simple(y,one-ell),simple(x,one-ell))
    second = mix(y,e/(k*(one-k)),simple(z,one-k),simple(x,one-k))
    gx = mix(x,g,first,second)
    c = mix(y,ell/k,gx,turn(kz,y,z))
    adjusted = mix(x,(j-a)/(high-a),c,turn(c,y,z))
    m = mix(z,sigma,simple(y,one-k),adjusted)
    theta = w*(one-w)/(r*(one-r))
    core = stack(y,(sigma*theta,simple(x,one-r)),(sigma*(one-theta),simple(z,one-r)),
                 (one-sigma,m))
    core = turn(core,x,z)  # (N,N,D) in x,y,z order
    for a in reversed(path[:-1]):
        old,w_old = r,h-r
        pz = simple(z,one-old)
        core = mix(x,(a-w_old)/(2*old-h),core,pz)
        core = mix(y,(2*a-h)/(old-h+a),core,pz)
        w = h-a
        retained = (a-w)/(old-w)
        theta = w*(one-w)/(a*(one-a))
        core = stack(z,(retained,core),((one-retained)*theta,simple(y,one-a)),
                     ((one-retained)*(one-theta),simple(x,one-a)))
        core = turn(core,y,z)
        r = a

    response, actual_fraction, entries = lib.evaluate_tree(field,core)
    s = response.gens[0]-response.one
    f = one+h-3*r
    p = response.convert(r,field)
    coefficient = (one-r)*(h-r)
    assert actual_fraction==f
    assert f==to_field(QQ(1,4))
    for i,q in enumerate((coefficient,coefficient,f*h-2*coefficient)):
        ideal = (1+response.convert(f+r,field)*s+response.convert(q,field)*s*s)/(1+p*s)
        assert not entries[i]-ideal
    outer = mix(z,one/3,turn(core,x,z),turn(core,y,z))
    scalar = mix(x,one/2,outer,turn(outer,y,z))
    lib.check_tensor(field,f,r,scalar)
    return scalar,field


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree",type=F,metavar="U",help="export a quarter-fraction tree")
    parser.add_argument("--steps",type=int,default=0,help="number of inverse-pole propagation steps")
    args=parser.parse_args()
    if args.steps<0:
        parser.error("Steps must be nonnegative.")
    if args.tree is not None:
        try:
            node,field = geometry(args.tree,args.steps)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(lib.tree_json(node,field)))
        return
    proof_checks()
    check_missed_propagation()
    for pole,steps in [(F(203,500),0),(F(40755,100000),1),(F(40811,100000),2),
                       (F(40834,100000),3)]:
        geometry(pole,steps)
        print(f"At f=1/4 and u={pole}, the two seed coefficients and full scalar tensor pass ({steps} steps).")


if __name__ == "__main__":
    main()
