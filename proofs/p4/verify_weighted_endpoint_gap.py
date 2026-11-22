"""Fixed-fraction exclusion from the two insulating endpoint conductivities."""

from fractions import Fraction as Q
from math import ceil, factorial, log

import sympy as sp

from verify_hall_onset_window import sqrt_upper


def winding_margins(U, maximum, I, radius, target_lo, target_hi):
    assert 4*radius**2>=I
    margins=[]
    for j in range(256):
        lo = -radius+2*radius*j/256
        hi = -radius+2*radius*(j+1)/256
        offset = 0 if lo<=0<=hi else min(abs(lo),abs(hi))
        J = I-4*offset**2
        if J<0:
            continue
        qlo,qhi=target_lo+lo,target_hi+hi
        alo,ahi=3*qlo-Q(1,2),3*qhi-Q(1,2)
        assert alo>0 and Q(1,2)-2*qhi>0
        left=alo*(Q(1,2)-2*qhi)-J/2
        G=sqrt_upper(maximum*J/2)
        right=4*ahi*U+8*ahi*G+6*U**2+24*U*G+26*G**2
        margins.append(left-right)
    assert min(margins)>0, float(min(margins))
    return margins


def logarithmic_winding_margins(integral, target_lo, target_hi):
    # Integral of exp(-s)/(s+1/450), bounded by (1+s/64)^(-64).
    u, k = Q(1,600), 64
    beta = 1-Q(1,450*k)
    log_upper = Q(10269,1000)
    assert sum(log_upper**j/factorial(j) for j in range(40)) > 450*k
    integral_bound = (log_upper-sum(beta**j/j for j in range(1,k)))/beta**k
    maximum = Q(709,500)
    assert integral_bound*Q(49,192) < maximum
    radius = Q(6,1000)
    assert 4*radius**2 >= integral
    margins = []
    for j in range(1024):
        lo = -radius+2*radius*j/1024
        hi = -radius+2*radius*(j+1)/1024
        qlo, qhi = target_lo+lo, target_hi+hi
        smallest_offset = 0 if lo <= 0 <= hi else min(abs(lo),abs(hi))
        p = qhi*(1-qhi)
        variance = (integral*p-smallest_offset**2)/(p+smallest_offset**2)
        if variance < 0:
            continue
        alo, ahi = 3*qlo-Q(1,2), 3*qhi-Q(1,2)
        assert alo > 0 and qhi < Q(1,4)
        left = alo*(Q(1,2)-2*qhi)-qhi*variance/2
        g = sqrt_upper(maximum*variance/2)
        right = 4*ahi*u+8*ahi*g+6*u**2+24*u*g+26*g**2
        margins.append(left-right)
    assert min(margins) > 0, float(min(margins))
    return min(margins)


def laplace_factor_upper(x):
    k = 64
    # The floating logarithm only proposes a bound verified by rational arithmetic.
    upper = Q(ceil(1000*log(k/float(x)))+1,1000)
    assert sum(upper**j/factorial(j) for j in range(40)) > k/x
    beta = 1-x/k
    bound = (upper-sum(beta**j/j for j in range(1,k)))/beta**k
    return sqrt_upper(bound)


def midpoint_winding_margin(integral, target_lo, target_hi):
    d, u = Q(2,3), Q(3,4000)
    initial = laplace_factor_upper(2*d*u)
    grid = [(Q(i,4000),laplace_factor_upper(2*d*Q(i,4000))) for i in range(4,93)]
    radius = Q(7,1000)
    assert 4*radius**2 >= integral
    margins = []
    for j in range(1024):
        lo = -radius+2*radius*j/1024
        hi = -radius+2*radius*(j+1)/1024
        qlo, qhi = target_lo+lo, target_hi+hi
        offset = 0 if lo <= 0 <= hi else min(abs(lo),abs(hi))
        p = qhi*(1-qhi)
        variance = (p*integral-offset**2)/(p+offset**2)
        if variance < 0:
            continue
        rms = sqrt_upper(Q(49,384)*variance)
        midpoint = min(max(x,u+rms*(initial+factor)) for x,factor in grid)
        half_gap = min(max(x,rms*factor) for x,factor in grid)
        alo, ahi = 3*qlo-Q(1,2), 3*qhi-Q(1,2)
        assert alo>0 and qhi<Q(1,4)
        left = alo*(Q(1,2)-2*qhi)-qhi*variance/2
        right = 4*ahi*midpoint+6*midpoint**2+2*half_gap**2
        margins.append(left-right)
    assert min(margins)>0, float(min(margins))
    return min(margins)


def hall_windows(deficit, radius, lower_tests, upper_tests):
    integral = 12*deficit
    assert 4*radius**2 >= integral
    boxes = []
    for j in range(512):
        left = -radius + 2*radius*j/512
        right = -radius + 2*radius*(j+1)/512
        distance = 0 if left <= 0 <= right else min(abs(left), abs(right))
        variance = integral - 4*distance**2
        if variance >= 0:
            boxes.append((Q(1,5)+left, Q(1,5)+right, variance))
    for z, target in lower_tests:
        a = 1/(z-1)
        values = []
        for lo, hi, variance in boxes:
            x_low = 1 - 1/(6*(lo+a)) - variance/(3*(lo+a)**2)
            center = hi+variance
            u_high = 1 - (center+2*a)/(6*(center+a)**2)
            assert x_low > 0
            values.append((3*x_low**2-u_high)/4)
        assert min(values) > target, (z, float(min(values)))
    for z, target in upper_tests:
        a = 1/(z-1)
        values = []
        for lo, hi, variance in boxes:
            p_low = 1 - (1+variance)/(6*lo)
            x_high = 1 - 1/(6*(hi+a)) + variance/(6*lo**2)
            assert 0 < p_low <= x_high < 1
            conditional_energy = p_low + (x_high-p_low)**2/(1-p_low)
            error = variance/(2*lo**2)
            values.append((3*x_high**2-conditional_energy+error)/4)
        assert max(values) < target, (z, float(max(values)))
    print(f"Hall window at endpoint tolerance {float(deficit):g}: "
          f"{len(boxes)} fitted-pole intervals passed.")


def main():
    U,d = Q(113,40000), Q(10)
    maximum = Q(39,25)
    t = sp.symbols("t")
    poly = sp.Poly(4*d*maximum*(t+U)**3-t**2*(1-t)*(2*d**2*(t+U)**2+2*d*(t+U)+1),t)
    assert poly.eval(0)>0 and poly.eval(1)>0 and poly.count_roots(0,1)==0
    gap = Q(7,10**6)
    I = 12*gap
    margins = winding_margins(U, maximum, I, Q(46,10000), Q(1,5), Q(1,5))
    assert Q(77,300)-16*Q(2,5)/25==Q(1,1500)
    assert Q(1,2)-Q(1,12)*5==Q(1,12)
    assert Q(1,2)-Q(1,12)*Q(5,4)==Q(19,48)
    # Necessary individual endpoint bands and finite/endpoint Hall readings.
    for deficit, hlo, hhi, llo, lhi in [
            (Q(116,10**7),Q(7335,100000),Q(9303,100000),Q(39520,100000),Q(39644,100000)),
            (Q(89,10**7),Q(7460,100000),Q(9184,100000),Q(39528,100000),Q(39637,100000)),
            (gap,Q(7560,100000),Q(9089,100000),Q(39535,100000),Q(39631,100000)),
            (Q(1,10**7),Q(8241,100000),Q(8425,100000),Q(39577,100000),Q(39590,100000))]:
        for h in (hlo,hhi):
            u=6-12*h
            assert (u-5)**2>300*deficit*(u-1)
        for l in (llo,lhi):
            v=6-12*l
            assert (4*v-5)**2>300*deficit*(v-1)
        assert hlo<Q(1,12)<hhi and llo<Q(19,48)<lhi
    err=Q(1,2)*I/Q(1,5)**2
    for mean in (6*Q(7560,100000),6*Q(9089,100000)):
        assert (mean**2-mean+5*err)/12 < -Q(202,10000)
    x=1-Q(124,6)/(1+124*Q(1,5))+Q(5,6)*sqrt_upper(5*I)
    assert x<Q(217,1000)
    assert (9*Q(217,1000)**2-6*Q(7560,100000)+5*err)/12 < -Q(2,1000)
    print(f"Endpoint deficit above {gap}, {len(margins)} rectangles, minimum winding margin {float(min(margins)):.9g}.")

    root_lo = Q(387298334,10**8)
    root_hi = root_lo + Q(1,10**8)
    assert root_lo**2 < 15 < root_hi**2
    target_lo, target_hi = 1/(1+root_hi), 1/(1+root_lo)
    threshold = Q(602103,100000)
    integral_bound = 12*target_hi**2*((40-root_lo)/6-threshold)
    weight15 = winding_margins(U, maximum, integral_bound, Q(43,10000), target_lo, target_hi)
    print(f"H+15L < {float(threshold):.5f}, minimum winding margin {float(min(weight15)):.9g}.")
    improved = Q(89,10**7)
    margin16 = logarithmic_winding_margins(12*improved, Q(1,5), Q(1,5))
    threshold15 = Q(602099,100000)
    integral15 = 12*target_hi**2*((40-root_lo)/6-threshold15)
    margin15 = logarithmic_winding_margins(integral15, target_lo, target_hi)
    print(f"Endpoint deficit > {float(improved):g} and H+15L < {float(threshold15):.5f}; "
          f"minimum margins {float(margin16):.8g}, {float(margin15):.8g}.")
    midpoint_deficit = Q(116,10**7)
    midpoint15 = Q(602093,100000)
    margin16 = midpoint_winding_margin(12*midpoint_deficit, Q(1,5), Q(1,5))
    integral15 = 12*target_hi**2*((40-root_lo)/6-midpoint15)
    margin15 = midpoint_winding_margin(integral15, target_lo, target_hi)
    print(f"Adaptive midpoint: endpoint deficit > {float(midpoint_deficit):g}, "
          f"H+15L < {float(midpoint15):.5f}; margins {float(margin16):.8g}, {float(margin15):.8g}.")
    for mean in (6*Q(7335,100000),6*Q(9303,100000)):
        err = Q(1,2)*12*midpoint_deficit/Q(1,5)**2
        assert (mean**2-mean+5*err)/12 < -Q(198,10000)
    hall_windows(midpoint_deficit,Q(6,1000),[(Q(25),Q(21,1000)),(Q(49),Q(15,100000))],
                 [(Q(58),-Q(1,10000)),(Q(60),-Q(8,10000)),(Q(125),-Q(1,100))])
    for mean in (6*Q(7460,100000),6*Q(9184,100000)):
        err = Q(1,2)*12*improved/Q(1,5)**2
        assert (mean**2-mean+5*err)/12 < -Q(2,100)
    cylinder_ratio = Q(1,2)+Q(8,10)+Q(1,32)+Q(1,10)+Q(26,300)+Q(4,10)
    assert cylinder_ratio < Q(192,100)
    hall_windows(improved, Q(52,10000),
                 [(Q(25),Q(22,1000)), (Q(49),Q(25,100000))],
                 [(Q(58),-Q(4,10000)),(Q(60),-Q(11,10000)),(Q(125),-Q(1,100))])
    hall_windows(gap, Q(46,10000),
                 [(Q(25),Q(227,10000)), (Q(50),Q(19,100000))],
                 [(Q(56),-Q(9,100000)), (Q(60),-Q(14,10000)), (Q(125),-Q(115,10000))])
    hall_windows(Q(1,10**7), Q(55,100000),
                 [(Q(25),Q(24,1000)), (Q(523,10),Q(7,10**6))],
                 [(Q(53),-Q(2,100000)), (Q(55),-Q(8,10000)), (Q(60),-Q(25,10000))])


if __name__=="__main__":
    main()
