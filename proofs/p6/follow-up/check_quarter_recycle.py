"""Certify shares for the upper ply transported from the seven-stage contact."""
from fractions import Fraction as F

from check_differential_band import Interval, SCALE, interval


def run():
    step = SCALE//(5*10**6)
    start, end = interval(F(1999,5000)).lo, interval(F(40101,100000)).hi
    minima = [SCALE]*16
    flagged = 0
    for lo in range(start,end,step):
        r = Interval(lo,min(lo+step,end))
        h = 3*r-F(3,4)
        t, s, w = 1-h, 1-2*h, h-r
        d = r-w
        n = (1-r)*w
        a = r*s/(2*t-r)
        p = h-a
        L = n+t*w*(1-w/p)
        x = (1-r)*a
        y = (1+h-2*r-p)*h-x-L
        # Seven-stage pole b at fixed h.
        b = 8*h*t/(7-8*h+(17-48*h+32*h*h).sqrt())
        ell = h-b
        a7 = b*s/(2*t-b)
        p7 = h-a7
        ab = (2*b-h)*s
        x7 = (1-b)*a7
        y7 = (1+h-2*b-p7)*h-x7-ab
        lam = w/a7
        qlo = lam*y7+(1-lam)*t*ell
        qhi = lam*x7+(1-lam)*t*ell
        q = (1-b)*w
        u = d/(b-w)*((1+h-r-2*b)*h-ab-q)
        rho = (b-r)/(b-p)
        tau = (p-w)/d
        c = (n-(1-rho)*q)/rho
        tests = [r-p7,b-r,p-w,r-p,q-qlo,qhi-q,u-t*w*d/r,
                 (2*r-h)*s-n, (1-w)*w, L-n]
        if lo >= interval(F(2001,5000)).lo:
            assert u.hi < n.lo
        # If the auxiliary upper current exceeds N, the ghost mix is needed.
        if u.hi >= n.lo:
            flagged += 1
            tests += [L-u,c-y,x-c,c-tau*u,tau*u+(1-tau)*r*(1-r)-c,
                      h*F(1,4)-u-n]
        assert min(v.lo for v in tests)>0,(r,tests)
        for i, val in enumerate(tests):minima[i]=min(minima[i],val.lo)
    print("boxes", (end-start)//step,"cyclic checks",flagged,"minima",minima)


if __name__ == "__main__":
    run()
