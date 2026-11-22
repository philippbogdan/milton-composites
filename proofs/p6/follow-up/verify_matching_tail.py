"""Uniform certificate for finite laminate contacts approaching the quarter-fraction limiting band."""
from fractions import Fraction as F
from pathlib import Path
import sys

import sympy as s
from check_differential_band import Interval,interval,SCALE,inverse_T


def build():
    h,a,K,r=s.symbols('h a K r')
    T=lambda x:1-h-(1-x)*(h-x)/(2*x-h)
    def J(K,r):
        return -(K**3+2*K*K*h-3*K*K+K*h*r-2*K*h-K*r+2*K-h**3+3*h*h-h*r-2*h+r)/(-K*K-K*h+2*K+h*r-r)
    out=[]
    for expr in [(T(a)-J(a,a))/(T(a)-a),(J(K,r)-J(a,r))/(K-a),(J(a,r)-J(a,a))/(r-a)]:
        num,den=s.fraction(s.factor(expr))
        if den.subs({h:F(119,250),a:F(41,100),K:F(41,100),r:F(41,100)})<0:num,den=-num,-den
        shift={h:h+s.Rational(119,250),a:a+s.Rational(41,100),K:K+s.Rational(41,100),r:r+s.Rational(41,100)}
        out.append([[ (power,interval(c)) for power,c in s.Poly(e.subs(shift,simultaneous=True),h,a,K,r).terms()] for e in (num,den)])
    # Independently verify the normal coefficient at both ends of the
    # continuous family of upper plies.
    k= s.symbols("k")
    ell=h-k; w=h-r; d=r-w; delta=1-h-K
    g=(k-r)/(k-ell); beta=(K-k)/(K-ell)
    A=(k-w)*delta; e=((1-r)*ell-A)/g; j=(1-k)*w
    Z=beta*((1-r)*k-(1-g)*e)+(1-beta)*(1-K)*w
    Q=d*(A+Z-j)/(k-w)
    k0=h-r*delta/(1-r+delta)
    assert s.cancel(Q.subs(k,k0)-d*(1-h-J(K,r)))==0
    assert s.cancel((Q-d*(1-h-k)).subs(K,T(k)))==0
    assert s.cancel((k-r)*(ell*(1-ell)-e)-(r-ell)*(2*k-h)*(T(k)-K))==0
    return out

def dd(h,a,b):
    return h*(2-h)/(2*(2*a-h)*(2*b-h))-F(1,2)

def kap(h):
    return (1-(1-4*h*(2-h)/3).sqrt())/2

def evaluate(terms,h,a,K,r):
    args=[]
    for x in [h-F(119,250),a-F(41,100),K-F(41,100),r-F(41,100)]:
        p=[interval(1),x]
        for j in range(4):p.append(p[-1]*x)
        args.append(p)
    values=[]
    for expr in terms:
        value=[]
        for entry in expr:
            out=interval(0)
            for powers,c in entry:
                for j,n in enumerate(powers):
                    if n:c=c*args[j][n]
                out=out+c
            value.append(out)
        values.append(value[0]/value[1])
    return values

def proof(h,u,v,terms):
    c=kap(h);a=c+u
    k0=u*dd(h,a,c);K=c+k0
    l0=k0*dd(h,K,c);lo=c+l0
    H=c+l0*dd(h,lo,c)
    da=u*(dd(h,a,c)-1)
    r=a+v*da
    base,jk,jr=evaluate(terms,h,a,H,r)
    w=h-r;d=r-w
    cap=w*(1-w)/(d*(K-w))
    bracket=dd(h,r,a)-jr-cap
    normalized=base-(1+dd(h,K,a)*(1+dd(h,lo,K)))*jk+cap+v*bracket
    return [normalized,r*(1-r)-w-w*(1-w),H-r,h-H,r-w,dd(h,a,c)-1]

def iterates(h, count):
    res=[h]
    for i in range(count):
        res.append(inverse_T(h,res[-1]))
    return res


def inv_box(h, target):
    # Both independent arguments of the inverse are increasing.
    lo=inverse_T(Interval(h.lo,h.lo),Interval(target.lo,target.lo))
    hi=inverse_T(Interval(h.hi,h.hi),Interval(target.hi,target.hi))
    return Interval(lo.lo,hi.hi)


def tvalue(h,z):
    return 1-h-(1-z)*(h-z)/(2*z-h)


def edge_seed(h):
    # At fixed h, the left side increases strictly with x, and decreases
    # strictly with h here. Use opposite slab endpoints in the bisections.
    def at(p):
        a,b=p/2,p
        for i in range(50):
            v=(a+b)/2
            if 2*p*(2*v-p)*(1-2*p)/(2*p-v) < (1-v)*(p-v):
                a=v
            else:
                b=v
        return interval(a).lo,interval(b).hi
    return Interval(at(F(h.lo,SCALE))[0],at(F(h.hi,SCALE))[1])


def discrete(h,n,part,terms):
    qlo=iterates(Interval(h.lo,h.lo),7)
    qhi=iterates(Interval(h.hi,h.hi),7)
    seq=[Interval(l.lo,u.hi) for l,u in zip(qlo,qhi)]
    a,K=seq[n+1],seq[n]
    ep=edge_seed(h)
    if n==5:ep=inv_box(h,ep)
    H=seq[n-2] if part else ep
    da=K-a
    if da.lo<=0:return -1
    v=Interval(SCALE//2,SCALE) if part else Interval(0,SCALE//2)
    r=a+v*da
    base,jk,jr=evaluate(terms,h,a,H,r)
    w=h-r;cap=w*(1-w)/((2*r-h)*(K-w))
    g=base+cap+v*(dd(h,r,a)-jr-cap)-(H-a)*jk/da
    checks=[g,r*(1-r)-w-w*(1-w),h-H]
    if not part:
        checks.append(H-tvalue(h,tvalue(h,a+da/2)))
    return min(q.lo for q in checks)


def finite_layers(terms):
    left=interval(F(47427,100000)).lo;end=interval(F(47549,100000)).hi
    # h ranges reached at f=1/4 and 40809/100000 <= r <= R(1/4).
    target_max=(5-interval(3).sqrt())/8
    threshold=interval(F(47502,100000))
    minimum=SCALE;count=0
    def verify(lo,hi,n,p):
        nonlocal minimum,count
        v=discrete(Interval(lo,hi),n,p,terms)
        if v>0:count+=1;minimum=min(minimum,v);return
        assert hi-lo>1000,(lo,hi,n,p,v)
        m=(lo+hi)//2
        verify(lo,m,n,p);verify(m,hi,n,p)
    for lo in range(left,end,SCALE//10**6):
        hi=min(lo+SCALE//10**6,end);h=Interval(lo,hi);r=(h+F(3,4))/3
        at_lo=iterates(Interval(lo,lo),7);at_hi=iterates(Interval(hi,hi),7)
        assert at_lo[4].lo>r.hi
        if lo>=threshold.lo:assert at_lo[5].lo>r.hi
        assert at_hi[7].hi-kap(Interval(lo,lo)).lo<interval(F(120,10**6)).lo
        ec=edge_seed(h);el=ec*(1-2*h)/(2-2*h-ec);ev=h-el;ew=h-ec
        assert min(y.lo for y in [el,ew-el,ec-ew,h-ec,ec*(1-ec)-ew-ew*(1-ew)])>0
    assert (3*target_max-F(3,4)).hi<end
    for n,stop in ((4,threshold.hi),(5,end)):
        for p in (0,1):verify(left,stop,n,p)
    print(f"Levels 4 and 5: {count} boxes; minimum normalized guard {minimum}/{SCALE}.")


def main():
    terms=build()
    finite_layers(terms)
    # Use only normalized and nonsingular order tests; H-r tends to zero.
    worst=SCALE; boxes=0; maxd=0
    def recurse(h,u,v,depth):
        nonlocal worst,boxes,maxd
        arr=proof(h,u,v,terms)
        m=min(z.lo for z in [arr[i] for i in (0,1,3,4,5)])
        if m>0:
            boxes+=1; worst=min(worst,m); maxd=max(maxd,depth);return
        if depth>=18:raise ValueError((h,u,v,[z.lo/SCALE for z in arr],depth))
        # h and u change the estimates more than v.
        arr=[h,u,v]; width=[(h.hi-h.lo)*1000,(u.hi-u.lo)*1000,(v.hi-v.lo)//40]
        i=max(range(3),key=lambda j: width[j]);z=arr[i];mid=(z.lo+z.hi)//2
        for zz in (Interval(z.lo,mid),Interval(mid,z.hi)):
            arr[i]=zz; recurse(*arr,depth+1)
    recurse(Interval(interval(F(47427,100000)).lo,interval(F(47549,100000)).hi),
            Interval(0,interval(F(120,10**6)).hi),Interval(0,SCALE),0)
    print(boxes,maxd,worst/SCALE)
if __name__=='__main__':main()
