"""Outward-rounded certificates for the two continued nine-stage contacts."""
from fractions import Fraction as Q
from math import isqrt

from check_differential_band import Interval, SCALE, interval


def sqrt_nonnegative(value):
    # The caller has established nonnegativity on the test domain.
    assert value.hi >= 0
    return Interval(isqrt(max(0,value.lo)*SCALE), 1+isqrt(value.hi*SCALE))


def run(f, left, right):
    q = interval
    minima = [SCALE]*12
    step = SCALE//1000000
    count = 0
    for lo in range(q(left).lo, q(right).hi, step):
        r = Interval(lo,min(lo+step,q(right).hi))
        h = 3*r+f-1
        t, delta, w = 1-h, 1-2*h, h-r
        denom = 3*(2-3*h)*w - h*delta
        ell = h*delta*w/denom
        a = h-ell
        d = a-ell
        big = d*delta
        excess = big-(1-a)*ell
        if excess.hi < 0:
            continue
        # Only the right side of the unique quartic root is being certified.
        excess = Interval(max(0, excess.lo),excess.hi)
        m = 1-a+delta
        c = 2*ell/a-1
        b = ell*d/a
        # c^2 and excess^2 in the radicand are nonnegative.
        assert c.hi < 0
        gamma = (-c*excess+sqrt_nonnegative(c*c*excess*excess+4*m*b*excess))/(2*m)
        ratio = m*gamma/(b-c*gamma)
        e = ell*(1-ell)-(d-gamma)*ratio
        alpha = w/ell
        theta = ell/(ell+gamma)
        qlow = theta*(big-delta*gamma)+(1-theta)*t*ell
        qhigh = h*(1+h-3*a)-big-qlow
        needed = ((r+a-h)*delta-(1-alpha)*t*ell)/alpha
        tests = [delta,w,denom,d,r-a,d/2-gamma,e,m-ratio,
                 t*ell/(ell+gamma)-ratio,needed-qlow,qhigh-needed,ell]
        assert min(x.lo for x in tests) > 0,(r,tests)
        minima = [min(a,b.lo) for a,b in zip(minima,tests)]
        count += 1
    print(f, count, minima)


if __name__ == "__main__":
    run(Q(1,4), Q(39707,100000), Q(9937,25000))
    run(Q(3,4), Q(15427,100000), Q(31,200))
