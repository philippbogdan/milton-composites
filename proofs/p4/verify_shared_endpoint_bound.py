"""Two negative-eigenvalue tests with a common Laplace weight for unrestricted laminates."""

from fractions import Fraction as F
from functools import cache
from math import isqrt

import sympy as sp

from verify_weighted_endpoint_gap import hall_windows, laplace_factor_upper
from verify_hall_onset_window import sqrt_upper


@cache
def factors(d,u):
    initial = laplace_factor_upper(2*d*u)**2
    grid = []
    for j in range(7,221):
        x = F(j,10000)
        b = laplace_factor_upper(2*d*x)
        cross = laplace_factor_upper(d*(u+x))
        joint = sqrt_upper(initial+2*cross**2+b**2)
        grid.append((x,b,joint))
    return grid


def verify(integral,q0,q1, *, a0=F(0),d=F(4,5),u=F(11,20000),
           shift=F(0),coefficient=None):
    if coefficient is None:
        assert a0==shift==0 and d>=F(1,2)
        coefficient = F(1,4)+(2*d-1)**2/(32*d)
    else:
        t = sp.symbols('t')
        poly = sp.Poly(4*coefficient*(t+shift)**2-
                       t*(a0+t)*(1+a0-t)*(1+2*d*(t+shift)),t)
        assert poly.eval(0)>0 and poly.eval(1)>0 and poly.count_roots(0,1)==0
    grid = factors(d,u)
    radius = F(7,1000)
    assert 4*radius**2/(1+2*a0)**2 >= integral
    margins=[]
    for j in range(1024):
        left = -radius+2*radius*j/1024
        right = -radius+2*radius*(j+1)/1024
        lo,hi = q0+left,q1+right
        dist = 0 if left<=0<=right else min(abs(left),abs(right))
        p = (a0+hi)*(1+a0-hi)
        variance = (p*integral-dist**2)/(p+dist**2)
        if variance<0:
            continue
        rms = sqrt_upper(coefficient*variance/2)
        mid = min(max(x,u+rms*joint) for x,_,joint in grid)
        gap = min(max(x,rms*b) for x,b,_ in grid)
        alo,ahi = 3*lo-F(1,2),3*hi-F(1,2)
        assert alo>0 and hi<F(1,4)
        lower = alo*(F(1,2)-2*hi)-hi*variance/2
        lower -= 4*ahi*shift+6*shift**2
        margins.append(lower-4*(ahi+3*shift)*mid-6*mid**2-2*gap**2)
    return min(margins)


if __name__=='__main__':
    target = F(1,5)
    deficit = F(128,10**7)
    m16=verify(12*deficit,target,target)
    sqrt15 = F(isqrt(15*10**20),10**10)
    lo,hi=1/(1+sqrt15+F(1,10**10)),1/(1+sqrt15)
    score15=F('6.02091')
    m15=verify(12*hi**2*((40-sqrt15)/6-score15),lo,hi)
    print('Shared-time midpoint margins for weights 16 and 15:',float(m16),float(m15))
    assert m16>F(17,10**6) and m15>F(88,10**6)
    # Ratio, spectral shift, time weight d, majorant, and certified deficit.
    finite_rows = (
        (5,'.004','24','7.08','.00000043'),
        (10,'.004','12','2.42','.00000133'),
        (25,'.003','6','1.05','.0000034'),
        (64,'.003','2','.426','.0000064'),
        (125,'.003','1','.288','.0000081'),
        (1000,'.0005','1','.282','.0000117'),
    )
    for z,shift,d,coefficient,deficit_z in finite_rows:
        a0 = F(1,z-1)
        finite_integral = 12*(1+2*a0)*F(deficit_z)/(1-F(1,z))
        finite = verify(finite_integral,target,target,a0=a0,d=F(d),u=F(7,10000),
                        shift=F(shift),coefficient=F(coefficient))
        print('Ratio',z,'shifted winding margin',float(finite),flush=True)
        assert finite>(F(39,10**6) if z==25 else 0)
    h_low,h_high,l_low,l_high = map(F,('.07284','.09351','.39517','.39647'))
    for h in (h_low,h_high):
        u = 6-12*h
        assert (u-5)**2 > 300*deficit*(u-1)
    for lower in (l_low,l_high):
        v = 6-12*lower
        assert (4*v-5)**2 > 300*deficit*(v-1)
    assert h_low<F(1,12)<h_high and l_low<F(19,48)<l_high
    err = F(1,2)*12*deficit/target**2
    for mean in (6*h_low,6*h_high):
        assert (mean**2-mean+5*err)/12 < -F('.01965')
    hall_windows(deficit,F('.0062'),[(F(25),F('.020')),(F(48),F('.0002'))],
                 [(F(60),-F('.0005'))])
