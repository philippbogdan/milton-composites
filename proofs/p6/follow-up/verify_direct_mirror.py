"""Verify a direct-order continuation of the (K) pole at one quarter."""
from fractions import Fraction as F

import sympy as sp
from sympy import QQ

from check_differential_band import Interval, SCALE, interval
import verify_full_upper as full


def source(h,K,b):
    t=1-h; delta=t-h
    l=h-b; a_b=b*delta/(1-b+delta);p_b=h-a_b
    a_big=(2*b-h)*delta; x_b=(1-b)*a_b; y_b=(1+h-2*b-p_b)*h-x_b-a_big
    w=h-K; d=K-w; n=(1-K)*w; a=K*delta/(1-K+delta);p=h-a
    x=(1-K)*a; L=n+t*w*(1-w/p); y=(1+h-2*K-p)*h-x-L
    lam=w/a_b; Q=(1-b)*w
    U=d/(b-w)*(h*(1+h-K-2*b)-a_big-Q)
    s=(1+h-3*K)*h-U-n
    rho=(b-K)/(b-p); tau=(p-w)/d; C=(n-(1-rho)*Q)/rho
    guards=[h-b,b-K,K-p_b,p-w,K-p,Q-lam*y_b-(1-lam)*t*l,
            lam*x_b+(1-lam)*t*l-Q,U-n,L-U,C-y,x-C,
            C-tau*U,tau*U+(1-tau)*K*(1-K)-C]
    return locals()


def prove_signs():
    r=sp.symbols("r"); h=3*r-sp.Rational(3,4); K=5*r-sp.Rational(6401,4000)
    w=h-r; d=r-w; gap=(1-r)*w-d*(1-2*h)
    e=w*(1-w)-gap*(K-w)/(K-r)
    w2=64*r*r-78*r+21
    b2=128000*r*r-58416*r+2807
    assert sp.cancel(gap+w2/8)==0
    assert sp.cancel(e-(4*r-3)*b2/(16*(16000*r-6401)))==0
    lo,hi=F(401497,10**6),F(401796,10**6)
    assert sp.Poly(w2,r).count_roots(lo,hi)==sp.Poly(b2,r).count_roots(lo,hi)==1
    middle=F(4017,10000)
    assert w2.subs(r,lo)>0>w2.subs(r,middle)
    assert b2.subs(r,middle)<0<b2.subs(r,hi)
    mesh=SCALE//10**8;smallest=SCALE;count=0
    for left in range(interval(lo).lo,interval(hi).hi,mesh):
        r=Interval(left,min(left+mesh,interval(hi).hi));h=3*r-F(3,4);K=5*r-F(6401,4000)
        b=8*h*(1-h)/(7-8*h+(17-48*h+32*h*h).sqrt())
        J=source(h,K,b);w=h-r;d=r-w; l=h-K
        excess=d*(1-h-K)-(1-r)*w;alpha=(r-l)/(K-l)
        raw=(1-K)*w-alpha*J["U"]
        guards=J["guards"]+[w,d,K-r,r-l,excess,raw,(1-alpha)*K*(1-K)-raw]
        bound=min(x.lo for x in guards)
        assert bound>0,(left,bound)
        smallest=min(smallest,bound);count+=1
    print(f"Direct mirror signs verified on {count} slabs; minimum lower numerator {smallest}/{SCALE}.")


def tensor(sample):
    r=QQ(sample.numerator,sample.denominator); h=3*r-QQ(3,4);K=5*r-QQ(6401,4000)
    rad=17-48*h+32*h*h
    field,root=full.field_tools.positive_root_field(rad)
    r,h,K=(field.convert(a,QQ) for a in (r,h,K))
    one=field.one;t=one-h
    b=8*h*t/(7-8*h+root)
    J=source(h,K,b)
    n,uq,s=J["n"],J["U"],J["s"]
    m=full.Materials(field,rad)
    def raw_lower(k,a,p):
        w=h-k
        return m.pair(0,w/p,m.simple(1,one-k),full.relabel(full.plain_coat(m,h,k,p),(1,2,0)))
    low_b=raw_lower(b,J["a_b"],J["p_b"])
    high_b=full.plain_coat(m,h,b,b)
    lam=J["lam"]
    raw=m.pair(0,lam,full.swap(low_b,0,2),full.swap(high_b,0,2))
    qylow=lam*J["y_b"]+(one-lam)*t*J["l"]
    qyhigh=lam*J["x_b"]+(one-lam)*t*J["l"]
    raw=m.pair(0,(J["Q"]-qylow)/(qyhigh-qylow),full.swap(raw,1,2),raw)
    high=full.swap(m.pair(1,J["d"]/(b-J["w"]),raw,m.simple(2,one-b)),0,1)
    C=J["C"];tau=J["tau"];rho=J["rho"]
    ghost=m.ideal(h,K,(uq,s,n))
    prop=(C-tau*uq)/((one-tau)*K*(one-K))
    via_ghost=m.mix(2,(tau,ghost),((one-tau)*prop,m.simple(1,one-K)),
                    ((one-tau)*(one-prop),m.simple(0,one-K)))
    real=raw_lower(K,J["a"],J["p"])
    real=m.pair(2,(C-J["y"])/(J["x"]-J["y"]),real,full.swap(real,0,1))
    joined=m.pair(0,(uq-n)/(J["L"]-n),real,via_ghost)
    returned=full.swap(m.pair(2,rho,joined,high),0,2)
    full.equal(returned,ghost)
    oriented=full.relabel(ghost,(1,2,0))  # N,U,S
    k,e,gam,_,_=full.first_parameters(h,r,K)
    upper=full.relabel(full.coat(m,h,K,oriented,uq,r,k),(1,2,0))
    low=m.pair(0,gam,full.gblock(m,2,0,1,k,h-r,r,e),upper)
    out=m.pair(2,(h-r)/(h-k),low,full.plain_coat(m,h,r,r))
    f=one/4;q=f*h/3
    full.equal(m.isotropize(out),m.ideal(h,r,(q,)*3))
    print(f"At f=1/4 and u={sample}, the auxiliary cycle and all three final functions were verified.")


if __name__=="__main__":
    prove_signs()
    tensor(F(40151,100000))
    tensor(F(4017,10000))
    tensor(F(40179,100000))
