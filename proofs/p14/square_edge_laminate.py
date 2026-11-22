"""Fourth angular moments of a finite planar laminate on the exact bulk edge."""
from fractions import Fraction


def matrix_moments(h, low, tilt):
    """Conditional matrix averages of Re(W+h) and |W+h|^2.

    The two coarse splits use angular normals 1 and -exp(i theta).
    The parameter tilt is 1-cos(theta). Reflecting half the grains
    gives a real phase mean without changing either returned moment.
    Fractions give exact rational results.
    """
    x = h / 2
    high = Fraction(1, 2)
    assert 0 < low < x < high and 0 <= tilt < 1
    low_share = (high - x) / (high - low)
    mean = 0
    square = 0
    for g, share in ((low, low_share), (high, 1 - low_share)):
        step = g - x
        norm = g**2 - 2*x*step*tilt
        amplitude = -2*tilt*x*step
        real_factor = 2*g - (g + 4*step)*tilt + 2*step*tilt**2
        weight = share*(1 - g)
        mean += weight*amplitude*real_factor/norm
        square += weight*amplitude**2*(4 - 2*tilt)/norm
    return mean, square


def angular_pair(h, low, tilt):
    """Return (z, c) for the reflection-symmetric planar grain."""
    mean, square = matrix_moments(h, low, tilt)
    return 1 - h + 2*mean - square/h, 1 - mean/h


def product_statistic(f, low, tilt):
    """Return the spatial core fourth statistic with the grain in every prism."""
    z, c = angular_pair(Fraction(1, 3), low, tilt)
    return 7*(1-f)*(7+10*f)/144 + 35*(1-f)*(z + 4*f*abs(c)/3)/96


def stopped_edge_pair(h, b, seed):
    """Stop a coordinate staircase at b and rotate a zero-mean seed inside it."""
    p=1-h
    assert 0 <= b <= h < 1 and 0 <= seed <= 1
    weight=p*b/(h*(1-b))
    return p+weight*(2*h-b-1+seed), 1-weight
