"""Rational outer bounds at an extreme spatial bulk using the first two Fourier orders."""

from fractions import Fraction as F
from functools import lru_cache
from heapq import heapify, heappop, heappush
from math import isqrt


def root_bounds(value):
    """Enclose a nonnegative rational square root, including very small values."""
    if not value:
        return F(0), F(0)
    shift = 55 + max(0, (value.denominator.bit_length() - value.numerator.bit_length() + 1) // 2)
    scale = 1 << shift
    numerator = value.numerator * scale**2
    base = isqrt(numerator // value.denominator)
    lo = F(base, scale)
    return lo, lo if base**2 * value.denominator == numerator else F(base + 1, scale)


@lru_cache(maxsize=8192)
def order_shares(f, lo, hi):
    """Lower bounds for q0 and for q2+q3+q4 on a closed fourth-statistic interval."""
    p = 1-f
    cap = 7*(8+f)/72
    error = cap-lo
    higher = 15*lo/((77+28*f)*(1-lo))
    if lo == 0:
        return F(0), higher
    _, deviation = root_bounds(72*error/(385*f))
    deviation = min(deviation,48*error/7)
    # The known mean component along LX removes error**2 from the squared residual.
    residual_square = F(1,4) if cap-hi <= F(1,2) <= error else max(
        error*(1-error),(cap-hi)*(1-cap+hi))
    _, residual = root_bounds(residual_square)
    smallest_energy = min(lo*(1-lo), hi*(1-hi))
    largest_energy = F(1,4) if lo <= F(1,2) <= hi else max(lo*(1-lo), hi*(1-hi))
    lower_y, _ = root_bounds(max(F(0), p/12-deviation))
    axial = max(F(0), 7*lower_y/24-residual)**2/largest_energy
    _, axial_field = root_bounds(F(49,576)*p/12)
    low_orders = (axial_field+residual)**2/smallest_energy
    return axial, max(higher, 1-low_orders)


@lru_cache(maxsize=8192)
def transverse_share_half(lo,hi,higher):
    """Lower bound on the combined orders three and four in an equal-volume cell."""
    cap = F(119,144)
    error = cap-lo
    if lo == 0 or error >= F(1,32):
        return F(0)
    affine = F(13681,1940400)*F(35,2)
    _, norm_a = root_bounds(affine)
    _, matrix_field = root_bounds(1-lo)
    _, norm_d = root_bounds((norm_a+2*matrix_field/3)**2+hi/9)
    _, root_seven = root_bounds(F(7))
    _, perturbation = root_bounds(7*(F(1,7)+F(1,6)+F(1,180))*error)
    energy = min(lo*(1-lo),hi*(1-hi))
    second = (perturbation+root_seven*norm_d/6)**2/energy
    return max(F(0),higher-second)


def stiffness_upper(matrix, core, f, z, gain):
    from angular_shear_sections import shift_parts
    from finite_staircase_sections import shifted
    k,m = matrix
    n = core[1]
    w = shifted(z,n,m,1/gain-max(m,n)) if gain else m+z*(n-m)
    num,den = shift_parts(3,False,k,m,w)
    return shifted(f,n,m,num/den)


def compliance_lower(matrix, core, f, z, gain):
    from angular_shear_sections import shift_parts
    from finite_staircase_sections import shifted
    k,m = matrix
    n = core[1]
    w = shifted(z,1/n,1/m,1/gain-max(1/m,1/n))
    num,den = shift_parts(3,True,1/k,1/m,w)
    return shifted(f,n,m,den/num)


@lru_cache(maxsize=256)
def spatial_opposite_shear(matrix, core, f):
    """Outer bound on the upper shear for a harder core or lower shear for a softer core."""
    matrix,core = tuple(map(F,matrix)),tuple(map(F,core))
    k,m = matrix
    l,n = core
    f = F(f)
    if min(k,l,m,n) <= 0 or not 0 <= f <= 1:
        raise ValueError("Positive moduli and a fraction between zero and one are required.")
    if f == 0 or n == m:
        return m
    if f == 1:
        return n
    cap = 7*(8+f)/72
    # Include intervals approaching the cap for arbitrarily small phase fractions.
    cuts = {cap*i/48 for i in range(49)}
    cuts.update(cap-cap/2**i for i in range(4,19))
    cuts.add(cap-f*(1-f)**2/16384)
    points = sorted(cuts)
    N = max(1/m,1/n)
    B = N/3+F(4,9)*max(1/k,1/l)
    modes = tuple((a/N+b/B)/70 for a,b in ((2,12),(5,10),(15,5),(35,0),(70,0)))
    best = min(modes)
    higher = min(modes[2:])
    transverse = min(modes[3:])
    stiffness_axial = (32/max(m,n)+24/(2*max(m,n)/3+max(k,l)/2))/70
    # Minimize a signed bound. The sign converts an upper shear into a minimum too.
    def signed_bound(lo,hi):
        q0, high_share = order_shares(f,lo,hi)
        if n > m:
            return -stiffness_upper(matrix,core,f,hi,q0*stiffness_axial)
        gain = best+q0*(modes[0]-best)+high_share*(higher-best)
        if f == F(1,2):
            gain += transverse_share_half(lo,hi,high_share)*(transverse-higher)
        return compliance_lower(matrix,core,f,hi,gain)

    intervals = [(signed_bound(lo,hi),lo,hi) for lo,hi in zip(points,points[1:])]
    heapify(intervals)
    probe = signed_bound(cap,cap)
    for _ in range(256):
        if probe-intervals[0][0] <= min(m,n)/10**7:
            break
        _,lo,hi = heappop(intervals)
        mid = (lo+hi)/2
        probe = min(probe,signed_bound(mid,mid))
        for a,b in ((lo,mid),(mid,hi)):
            heappush(intervals,(signed_bound(a,b),a,b))
    # The retained intervals always cover [0,cap], including at the subdivision limit.
    return -intervals[0][0] if n>m else intervals[0][0]
