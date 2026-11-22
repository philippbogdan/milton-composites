"""Check the two recipes bridging 5/32 to rho at phase fraction 3/4."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys

import sympy as sp
from sympy import QQ

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_band as field_tools
from check_differential_band import Interval, SCALE, interval


LOW=Q(5,32)
SWITCH=Q(3163,20000)
HIGH=Q(158391,10**6)


def first_parameters(h,r,K):
    t,w,d=1-h,h-r,2*r-h
    l=h-K
    N=(1-r)*w
    A=d*(t-h)
    gap=N-A
    gamma=(K-r)/(K-w)
    excess=d*(t-K)-N
    c=gap/(gamma*excess)
    k=(w+c*r)/(1+c)
    e=w*(1-w)-gap/gamma
    alpha=(r-l)/(K-l)
    return k,e,gamma,excess,alpha


def recycled(h,K):
    t,delta=1-h,1-2*h
    l=h-K
    n, a = (1-K)*l, (K-l)*delta
    s = (1+h-3*K)*h-n-a
    v = K*delta/(1-K+delta)
    p=h-v
    c=1+h-2*K-p
    x=(1-K)*v
    q=n+t*l*(1-l/p)
    y=c*h-x-q
    tau=(p-l)/(K-l)
    normal=c*h-a-(1-p)*l
    split=(a-n)/(q-n)
    return n,a,s,v,p,c,x,q,y,tau,normal,split


def certify_first(r):
    K=interval(Q(67,400))
    h=3*r-Q(1,4); w=h-r; ell=h-K
    n,a,s,v,p,c,x,q,y,tau,normal,split=recycled(h,K)
    k,e,gamma,excess,alpha=first_parameters(h,r,K)
    raw=(1-K)*w-alpha*s
    tests=[ell,p-ell,K-p,1-2*h,a-n,q-a,normal-y,x-normal,
           normal-tau*s,tau*s+(1-tau)*K*(1-K)-normal,
           K-r,r-ell,r-w,w,excess,e,raw,(1-alpha)*K*(1-K)-raw]
    return min(v.lo for v in tests)


def certify_second(r):
    h=3*r-Q(1,4); t=1-h; w=h-r; d=r-w
    K=(3*t-(t*(9-17*h)).sqrt())/2
    delta=t-K; b=(K-r)/(K-w); m=1-r+delta
    excess=d*delta-(1-r)*w
    # Restricted to the proved domain r<=rho, where excess>=0.
    if excess.hi<0:
        return SCALE
    L=Interval(isqrt(max(0,excess.lo)*SCALE),1+isqrt(excess.hi*SCALE))
    z=((1-2*b)*L+(((1-2*b)*L)*((1-2*b)*L)+4*m*b*d).sqrt())/(2*m)
    gamma=L*z
    cap=w*(1-w)
    e=cap-(d-gamma)*L/z
    tests=[h/2-w,K-r,h-K,1-2*h,w,d-2*gamma,e,
           r*(1-r)-cap-e,t*z*(K-r)/(K-r+gamma)-L]
    return min(v.lo for v in tests)


def certificate():
    r,h,k,G=sp.symbols("r h k G")
    w,d,t=h-r,2*r-h,1-h
    high=sp.symbols("u")
    n=(1-r)*w; a=d*(t-h); ex=d*(t-high)-n; gap=n-a
    gam=(high-r)/(high-w)
    c=gap/(gam*ex)
    p=(w+c*r)/(1+c)
    e=w*(1-w)-gap/gam
    assert sp.cancel((1-p)*w-(r-p)*e/d-(p-w)*(t-high))==0
    assert sp.cancel(gam*e+(1-gam)*(1-high)*w-a)==0

    delta=t-high; m=1-r+delta
    p=r-G; l=w+G; b=(high-r)/(high-w)
    e=w*(1-w)-(d-G)*ex/G
    small=(p-w)*delta; j=(1-r)*l
    x=b*e+(1-b)*(1-high)*w
    zz=b*((1-p)*r-(1-G/d)*e)+(1-b)*(1-high)*l
    mu=(p-l)/(r-l)
    py=(1-mu)*(1-r)*p+mu*x
    lam=(high-r)/(high-p)
    v_m=lam*j+(1-lam)*(1-high)*w
    hz=(high-p)/(high-w)*e+(p-w)/(high-w)*(1-high)*w
    v_h=lam*hz+(1-lam)*(1-high)*w
    for expression in [G*(py-small)-(m*G**2+(2*b-1)*ex*G-b*d*ex),
                       zz-j-b*(d-G)/d*(r*(1-r)-w*(1-w)-e),
                       v_m-n -t*G*(high-r)/(high-r+G), v_h-n+b*(w*(1-w)-e),
                       j-small-(m*G-ex)]:
        assert sp.cancel(expression)==0

    hf=3*r-sp.Rational(1,4)
    tt=lambda z:1-h-(1-z)*(h-z)/(2*z-h)
    q=2432*r**4-2800*r**3+1140*r**2-221*r+16
    assert sp.cancel(gap.subs(h,hf)+(2*r-1)*(32*r-5)/8)==0
    assert sp.cancel((tt(tt(r))-h).subs(h,hf)+q/((4*r-1)*(208*r**2-152*r+19)))==0
    assert sp.Poly(q,r).count_roots(SWITCH,HIGH)==1
    assert q.subs(r,SWITCH)>0>q.subs(r,HIGH)
    assert sp.Poly(208*r**2-152*r+19,r).count_roots(SWITCH,HIGH)==0
    assert (208*r**2-152*r+19).subs(r,SWITCH)>0
    step=SCALE//10**7
    for label,lo,hi,check in [("recycled",LOW,SWITCH,certify_first),
                              ("two-coefficient",SWITCH,HIGH,certify_second)]:
        end=interval(hi).hi
        counts=0;minimum=SCALE
        for start in range(interval(lo).lo,end,step):
            v=check(Interval(start,min(start+step,end)))
            assert v>0,(label,start,v)
            minimum=min(v,minimum);counts+=1
        print(f"{label}: {counts} boxes, minimum certified guard {minimum}/{SCALE}")


class Materials:
    """Direct series/parallel tensor arithmetic over an exact contrast field."""
    def __init__(self,field,radicand):
        self.fld=field; self.radicand=radicand
        self.zf=field.frac_field("s"); self.s=self.zf.gens[0]
        self.p1=(field.one,(1+self.s,)*3);self.p2=(field.zero,(self.zf.one,)*3)
    def mix(self,axis,*plies):
        one=self.fld.one
        assert sum((v for v,_ in plies),self.fld.zero)==one
        assert all(field_tools.coefficient_sign(v,self.fld,self.radicand)>=0 for v,_ in plies)
        f=sum((v*a[0] for v,a in plies),self.fld.zero)
        terms=[(self.zf.convert(v,self.fld),a[1]) for v,a in plies if v]
        entries=[]
        for j in range(3):
            if j==axis:
                entries.append(self.zf.one/sum((v/k[j] for v,k in terms),self.zf.zero))
            else:
                entries.append(sum((v*k[j] for v,k in terms),self.zf.zero))
        return f,tuple(entries)
    def pair(self,axis,v,a,b):
        return self.mix(axis,(v,a),(self.fld.one-v,b))
    def simple(self,axis,c):
        return self.pair(axis,c,self.p1,self.p2)
    def ideal(self,h,r,q):
        f=1+h-3*r;s=self.s
        embed=lambda x:self.zf.convert(x,self.fld)
        return f,tuple((1+embed(f+r)*s+embed(v)*s**2)/(1+embed(r)*s) for v in q)
    def isotropize(self,a):
        a=self.pair(2,self.fld.one/2,a,swap(a,0,1))
        D=self.pair(2,self.fld.one/3,swap(a,0,2),swap(a,1,2))
        return self.pair(0,self.fld.one/2,D,swap(D,1,2))


def swap(a,i,j):
    indices=list(range(3));indices[i],indices[j]=indices[j],indices[i]
    return a[0],tuple(a[1][k] for k in indices)


def relabel(a,order):
    return a[0],tuple(a[1][order.index(j)] for j in range(3))


def equal(a,b):
    assert a[0]==b[0] and all(not (x-y) for x,y in zip(a[1],b[1]))


def plain_coat(m,h,a,b): # (a,b,h)
    t=1-h
    inner=m.mix(1,((h-b)/h,m.simple(2,t)),(b*(t-h)/(h*t),m.simple(0,t)),(b/t,m.p2))
    return m.pair(0,(a+b-h)/b,inner,m.simple(2,t))


def gblock(m,i,j,k,v,lo,hi,e):
    first=m.pair(k,e/(lo*(1-lo)),m.simple(j,1-lo),m.simple(i,1-lo))
    second=m.pair(j,e/(hi*(1-hi)),m.simple(k,1-hi),m.simple(i,1-hi))
    return m.pair(i,(hi-v)/(hi-lo),first,second)


def seed_recycled(m,h,K):
    n,a,s,v,p,c,x,q,y,tau,C,split=recycled(h,K)
    l=h-K; t=1-h
    high=m.simple(1,1-K)
    raw=m.pair(0,l/p,high,relabel(plain_coat(m,h,K,p),(1,2,0)))
    raw=m.pair(2,(C-y)/(x-y),raw,swap(raw,0,1))
    G=m.ideal(h,K,(s,a,n))
    prop=(C-tau*s)/((1-tau)*K*(1-K))
    B=m.mix(2,(tau,G),((1-tau)*prop,m.simple(1,1-K)),((1-tau)*(1-prop),m.simple(0,1-K)))
    lower=m.pair(0,split,raw,B)
    reproduced=swap(m.pair(2,l/v,lower,plain_coat(m,h,K,K)),1,2)
    equal(G,reproduced)
    return relabel(G,(1,2,0)),s   # N,S,A


def seed_b1(m,h,K):
    l=h-K; t=1-h; n=(1-K)*l; d=(t-K)*(2*K-h)
    alpha=(K-l)/K
    split=l*(1-l)/(K*(1-K))
    high=relabel(plain_coat(m,h,K,K),(1,2,0))
    seed=m.mix(0,(alpha,high),((1-alpha)*split,m.simple(2,1-K)),
               ((1-alpha)*(1-split),m.simple(1,1-K)))
    equal(seed,m.ideal(h,K,(n,n,d)))
    return seed,n


def coat(m,h,K,seed,Y,a,b):
    l=h-K; n=(1-K)*l; alpha=(a-l)/(K-l)
    y=(1-K)*(h-a)
    prop=(y-alpha*Y)/((1-alpha)*K*(1-K))
    first=m.mix(0,(alpha,seed),((1-alpha)*prop,m.simple(2,1-K)),
                ((1-alpha)*(1-prop),m.simple(1,1-K)))
    out=m.pair(1,(a+b-h)/(a-l),first,m.simple(2,1-K))
    return out


def check_first(r):
    m=Materials(QQ,QQ.zero); r=QQ(r.numerator,r.denominator);h=3*r-QQ(1,4);K=QQ(67,400)
    w=h-r;t=1-h
    seed,Y=seed_recycled(m,h,K)
    k,e,gam,_,_=first_parameters(h,r,K)
    high=relabel(coat(m,h,K,seed,Y,r,k),(1,2,0))
    low=gblock(m,2,0,1,k,w,r,e)
    lower=m.pair(0,gam,low,high)
    root=m.pair(2,w/(h-k),lower,plain_coat(m,h,r,r))
    iso=m.isotropize(root);f=QQ(3,4);q=f*h/3
    equal(iso,m.ideal(h,r,(q,)*3))
    print(f"First recipe at f=3/4, u={r}: the seed cycle and final scalar contrast function agree.")


def check_second(v):
    v=QQ(v.numerator,v.denominator)
    K=(1-2*v)/(2-v-2*v*v);h=(1+v)*K;r=(h+QQ(1,4))/3
    w=h-r;t=1-h;d=r-w;b=(K-r)/(K-w)
    delta=t-K; excess=d*delta-(1-r)*w; m0=1-r+delta
    rad=((2*b-1)*excess)**2+4*m0*b*d*excess
    field,radical=field_tools.positive_root_field(rad); one=field.one
    K,h,r,w,t,d,b,delta,excess,m0=[field.convert(x,QQ) for x in (K,h,r,w,t,d,b,delta,excess,m0)]
    gma=((1-2*b)*excess+radical)/(2*m0)
    k=r-gma;l=w+gma
    e=w*(one-w)-(d-gma)*excess/gma;small=(k-w)*delta;j=(one-r)*l
    zz=b*((one-k)*r-(one-gma/d)*e)+(one-b)*(one-K)*l
    m=Materials(field,rad); seed,Y=seed_b1(m,h,K)
    def kb(a,b0):return coat(m,h,K,seed,Y,a,b0)
    left=gblock(m,0,1,2,k,w,r,e)
    middle=m.pair(1,b,left,swap(kb(k,r),1,2))
    turned=m.pair(0,(j-small)/(zz-small),middle,swap(middle,1,2))
    mm=swap(m.pair(2,gma/(r-l),m.simple(1,one-r),turned),0,1)
    other_g=gblock(m,2,0,1,k,w,r,e)
    bx=relabel(kb(r,k),(1,2,0))
    HH=swap(m.pair(0,(K-k)/(K-w),other_g,bx),0,1)
    lam=(K-r)/(K-k)
    vm=lam*j+(one-lam)*(one-K)*w
    vh=(one-r)*w-b*(w*(one-w)-e)
    share=(d*delta-vh)/(vm-vh)
    low=m.mix(1,(lam*share,mm),(lam*(one-share),HH),((one-lam),swap(kb(r,k),1,2)))
    root=m.pair(2,lam,low,kb(r,r))
    f=3*one/4;q=f*h/3
    equal(m.isotropize(root),m.ideal(h,r,(q,)*3))
    print(f"Second recipe at f=3/4, u={field.to_sympy(r)}: the full scalar contrast function agrees.")


if __name__=="__main__":
    certificate()
    check_first(LOW)
    check_first(Q(157,1000))
    check_first(SWITCH)
    check_second(Q(21,53))
