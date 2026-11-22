"""One-sided tests from two uniformly elliptic experiments on the same cell."""

from fractions import Fraction as Q

import sympy as sp

from verify_hall_onset_window import sqrt_upper


def certify(z, U, d, maximum, gap):
    a=Q(1,z-1)
    diameter=1+2*a
    q0=Q(1,5)
    w=((a+q0)/diameter)**2
    v=((1+a-q0)/diameter)**2
    cap=(w+v)*(1+Q(1,z))/2-(1-Q(1,z))/(12*diameter)
    I=12*diameter*gap/(1-Q(1,z))
    K=4/diameter**2
    radius=sqrt_upper(I/K)
    t=sp.symbols("t")
    numerator=t*(a+t)*(1+a-t)*(2*d**2*(t+U)**2+2*d*(t+U)+1)
    bound=sp.Poly(4*d*maximum*(t+U)**3-numerator,t)
    assert bound.eval(0)>0 and bound.eval(1)>0 and bound.count_roots(0,1)==0
    margins=[]
    for j in range(256):
        lo=-radius+2*radius*j/256
        hi=-radius+2*radius*(j+1)/256
        dist=0 if lo<=0<=hi else min(abs(lo),abs(hi))
        J=I-K*dist**2
        if J<0:
            continue
        qlo,qhi=q0+lo,q0+hi
        A_lo,A_hi=3*qlo-Q(1,2),3*qhi-Q(1,2)
        assert A_lo>0 and Q(1,2)-2*qhi>0
        G=sqrt_upper(maximum*J/2)
        lower=A_lo*(Q(1,2)-2*qhi)-J/2
        upper=4*A_hi*U+8*A_hi*G+6*U**2+24*U*G+26*G**2
        margins.append(lower-upper)
    assert min(margins)>0, (z,float(min(margins)))
    print(f"Z={z}: weights {w}, {v}, ceiling {cap} less {gap}; winding margin {float(min(margins)):.8g}.")


if __name__=="__main__":
    for args in [
        (5,Q(31,5000),Q(107,2),Q(311,20),Q(23,10**8)),
        (10,Q(31,5000),Q(34),Q(691,100),Q(73,10**8)),
        (25,Q(31,5000),Q(21),Q(84,25),Q(18,10**7)),
        (64,Q(11,2000),Q(72,5),Q(219,100),Q(33,10**7)),
        (125,Q(47,10000),Q(61,5),Q(187,100),Q(44,10**7)),
    ]:
        certify(*args)
