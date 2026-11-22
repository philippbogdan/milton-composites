"""Continuum angular and finite-contrast certificates for a spatial graded cell."""

from fractions import Fraction as F
from math import factorial, sqrt
from pathlib import Path

import numpy as np

from verify_graded_planar_cell import jackson, pair_mean, transform_axis


def transform3(values, sign):
    for axis in range(3):
        values = transform_axis(values, axis, sign)
    return values


def harmonics(vector, degree):
    """Real unit spherical-harmonic vector with the Legendre addition normalization."""
    x, y, z = vector
    coefficients = [-.5, 0, 1.5] if degree == 2 else [3/8, 0, -30/8, 0, 35/8]
    azimuth = np.ones_like(z, dtype=complex)
    for order in range(degree+1):
        value = np.polynomial.polynomial.polyval(z, coefficients)
        if order:
            normalization = sqrt(2*factorial(degree-order)/factorial(degree+order))
            component = (-1)**order * normalization * value * azimuth
            yield component.real
            yield component.imag
        else:
            yield value
        azimuth *= x+1j*y
        coefficients = [j*c for j,c in enumerate(coefficients) if j]


def angular_certificate():
    with np.load(Path(__file__).with_name("spatial_graded_edge.npz")) as cell:
        density = cell["density"].astype(np.int64)
        normal = np.moveaxis(cell["normal"].astype(np.int64), -1, 0)
    n = 32
    assert density.shape == (n,)*3 and normal.shape == (3,n,n,n)
    assert density.min() >= 0 and density.max() <= 4096 and density.sum() == 2048*n**3
    norm2 = np.sum(normal*normal,axis=0)
    assert norm2.min() > 1021**2 and norm2.max() < 1027**2
    normal = normal/np.sqrt(norm2)
    k = np.arange(2-n, n-1)
    vector = np.stack(np.meshgrid(k,k,k,indexing="ij"))
    lengths = np.sqrt(np.sum(vector*vector,axis=0))
    direction = vector/np.maximum(lengths,1)
    weight = jackson(n)
    window = weight[:,None,None]*weight[None,:,None]*weight[None,None,:]
    grid = np.ix_(k%n,k%n,k%n)
    size = 4*n
    fine = np.ix_(k%size,k%size,k%size)

    def coefficients(values):
        return transform3(values.astype(complex),-1)[grid]*window/n**3

    def sample(coefs):
        data = np.zeros((size,)*3,dtype=complex)
        data[fine] = coefs
        return transform3(data,1).real

    th = coefficients(density/4096)
    theta = sample(th)
    assert np.max(abs(theta)) < 1.000001 and np.min(theta) > -0.000001
    output = []
    for degree in (2,4):
        result = theta*(1-theta)**2
        for symbol,ply in zip(harmonics(direction,degree),harmonics(normal,degree)):
            symbol[lengths==0] = 0
            field = sample(th*symbol)
            average_ply = sample(coefficients(ply))
            assert np.max(abs(field)) < 4 and np.max(abs(average_ply)) < 1.000001
            result += theta*field**2 + 2*theta*(1-theta)*field*average_ply
        output.append(4*pair_mean(result))
    allowance = 1e-5
    assert .85998 < output[0]-allowance < output[0]+allowance < .86001
    assert .22124 < output[1]-allowance < output[1]+allowance < .22127
    return output


def finite_sections():
    from finite_staircase_sections import attainable_interval
    from spatial_four_tests import exact_four_test_fiber
    from verify_bounds import shifted_mean

    b = F(512,1715)
    out = []
    for sign,delta in ((1,F(1,100)),(-1,F(1,1000))):
        a = F(242,343) + sign*F(12,49)
        phase = (1+sign*delta,1+delta)
        matrix = 1+(delta/2)/(1+delta*F(9,35))
        for u, lower, upper in [(F(7,50),0,F(778,1000)), (F(43,50),F(224,1000),1)]:
            v = u*(1+delta)/(1+delta*u)
            if u == F(7,50):
                assert v < F(18,100)
                assert 1-F(22127,100000)-(1-F(85998,100000)-u) > upper
            else:
                assert u > F(82,100)
                assert F(22127,100000)+(v-F(85998,100000)) < lower
            bulk = shifted_mean(phase[0],1,F(1,2),F(4,3)*(1+delta*u))
            factor = 20/delta**3
            left, right = a*v+b*lower, a*u+b*upper
            if sign == 1:
                factor *= (1+delta*F(9,35))**2
                right /= 1+delta
            else:
                error = 5*F(18,35)*delta/(1-delta)
                left += error
                right -= error
            inner = [matrix+left/factor,matrix+right/factor]
            outer = exact_four_test_fiber(phase,(1,1),F(1,2),bulk)
            old = attainable_interval(3,phase,(1,1),F(1,2),bulk)
            assert outer[0] < inner[0] < old[0] <= old[1] < inner[1] < outer[1]
            coverage = (inner[1]-inner[0])/(outer[1]-outer[0])
            assert coverage > (F(735,1000) if sign == 1 else F(759,1000))
            out.append((bulk, inner, outer, coverage))
    return out


if __name__ == "__main__":
    print("Angular fractions",angular_certificate(),flush=True)
    for bulk,inner,outer,coverage in finite_sections():
        print(bulk, inner, outer, float(coverage))
