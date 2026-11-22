"""Exact enclosures for the crossed high-sheet plies of CROSSED_QUARTER.md."""
from fractions import Fraction as F

from check_differential_band import Interval, SCALE, interval


def seeds(h):
    t, s = 1-h, 1-2*h
    k = 4*h*t/(3*t+(9*t*t-8*h*t).sqrt())
    ell = h-k
    n = (1-k)*ell
    d = (t-k)*(2*k-h)
    c = (d-n)/(t+s)
    m = (d/ell-h)/(t+s)
    b7 = 8*h*t/(7-8*h+(17-48*h+32*h*h).sqrt())
    return t, s, k, ell, n, d, c, m, b7


def run():
    start = interval(F(3954,10000)).lo
    end = interval(F(3971,10000)).hi
    step = SCALE//100000
    minima = [10*SCALE]*10
    count = 0
    for lo in range(start,end,step):
        target = Interval(lo,min(lo+step,end))
        h = 3*target-F(3,4)
        t, s, k, ell, n, d, c, m, b7 = seeds(h)
        if target.lo>b7.hi:
            continue
        for a in range(target.lo,b7.hi,step):
            x = Interval(a,min(a+step,b7.hi))
            u = x-k
            alpha = (h-x)/ell
            z_lower = k+c-m*u
            z_upper = k+c
            tests = [t-h,ell,m,c-u,u,z_lower-ell,h-z_upper]
            # Each pair of orientation bounds is affine in the input's third pole.
            for p in [z_lower,z_upper]:
                required = (k+p-h)*s
                amount = (p-ell)/k
                lower = amount*t*ell
                upper = lower+(1-amount)*k*(1-k)
                tests.extend([required-lower,upper-required])
            required = h*(1+h-3*x)/3
            q0 = d*(h-x)/ell
            q1 = alpha*s*(k+x-h)+(1-alpha)*t*(h-x)
            tests.extend([required-q1,q0-required])
            if len(minima)<len(tests):minima.extend([SCALE]*(len(tests)-len(minima)))
            assert min(v.lo for v in tests)>0,(target,x,tests)
            for i,v in enumerate(tests):minima[i]=min(minima[i],v.lo)
            count+=1
    _,_,k,_,_,_,c,m,bb=seeds(interval(F(438,1000)))
    assert (k+c/(1+m)).hi < interval(F(396,1000)).lo < bb.lo
    print("boxes",count,"minimum numerators at scale",SCALE,minima)


if __name__=="__main__":
    run()
