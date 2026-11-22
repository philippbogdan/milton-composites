"""Exact-bulk planar shear witnesses from two nested coatings of the original phases."""

from fractions import Fraction as F

from finite_staircase_sections import square_crystal_shear_bounds


def nested_shears(inner_matrix, outer_matrix, outer_fraction, bulk):
    """Two sharp endpoint enclosures for a square inner grain and arbitrary outer normal laws."""
    l, n = map(F, inner_matrix)
    k, m = map(F, outer_matrix)
    f, bulk = F(outer_fraction), F(bulk)
    if k == l or m == n or bulk == k or not 0 < f < 1:
        raise ValueError("The two bulk and shear contrasts must be nonzero, with an interior fraction.")
    h = ((1-f)/(bulk-k)-1/(l-k)-f/(k+m))/(1/(k+n)-1/(k+m))
    if not 0 <= h <= f:
        raise ValueError("The prescribed bulk lies outside the two-coating interval.")
    q = (1-f)/(1-h)
    a = n+h*(m-n)/(1+(1-h)*(m-n)/(l+n))
    b = n+h*(m-n)/(1+(1-h)*(m-n)/n)
    x, y = 1/(2*(a-m)), 1/(2*(b-m))
    center = (x+y)/2+(1-q)*(1/m+1/(k+m))/4
    deviation = abs(x-y)/2
    radius = (1-q)*(1/m-1/(k+m))/4
    endpoints = []
    for r in (max(0, deviation-radius), deviation+radius):
        first, second = (m+q/(2*(center+v)) for v in (-r, r))
        endpoints.append((first, first) if r == 0 else square_crystal_shear_bounds(bulk, first, second))
    return tuple(endpoints)


def section(first, second, first_fraction, bulk):
    endpoints = (*nested_shears(first, second, 1-first_fraction, bulk),
                 *nested_shears(second, first, first_fraction, bulk))
    # Each exact shear is enclosed. Round toward the interior of the attained interval.
    return min(hi for lo, hi in endpoints), max(lo for lo, hi in endpoints)
