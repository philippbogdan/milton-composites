"""Continuum angular certificate for the half-fraction graded planar cell.

The nonnegative interpolation kernels make the geometry a finite Fourier
polynomial. The radix-two transform below has an explicit roundoff bound.
No discretization limit or numerical equilibrium solve enters the certificate.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path

import numpy as np


@lru_cache(maxsize=None)
def twiddles(length, sign):
    # Reduce to the nearest quadrant. The Taylor polynomials are evaluated
    # on [-pi/4, pi/4]. All rotation errors are below 1e-14 in modulus.
    j = np.arange(length // 2, dtype=np.int64)
    quadrant = (4*j + length//2) // length
    x = (3.141592653589793 / 2) * ((4*j - quadrant*length) / length)
    cosine = np.full(x.shape, (-1.)**10 / factorial(20))
    sine = np.full(x.shape, (-1.)**10 / factorial(21))
    for k in reversed(range(10)):
        cosine = (-1.)**k / factorial(2*k) + x*x*cosine
        sine = (-1.)**k / factorial(2*k+1) + x*x*sine
    positive = np.array([1, 1j, -1, -1j])[quadrant % 4] * (cosine + 1j*x*sine)
    return positive if sign == 1 else np.conj(positive)


def transform_axis(values, axis, sign):
    a = np.swapaxes(values, axis, -1)
    n = a.shape[-1]
    assert n == 1 << (n.bit_length()-1)
    reverse = np.array([int(format(j, f"0{n.bit_length()-1}b")[::-1], 2)
                        for j in range(n)])
    a = np.ascontiguousarray(a[..., reverse])
    for level in range(1, n.bit_length()):
        length = 1 << level
        half = length // 2
        blocks = a.reshape(a.shape[:-1] + (-1, length))
        left = blocks[..., :half].copy()
        right = blocks[..., half:] * twiddles(length, sign)
        blocks[..., :half] = left + right
        blocks[..., half:] = left - right
    return np.swapaxes(a, axis, -1)


def transform(values, sign):
    return transform_axis(transform_axis(values, 0, sign), 1, sign)


def jackson(n):
    # Integer autocorrelations fit exactly in binary64 before division.
    m = n//2
    tent = m - np.abs(np.arange(1-m, m, dtype=np.int64))
    weights = np.convolve(tent, tent)
    return weights/weights[2*m-2]


def coefficients(values, modes, window):
    discrete = transform(np.asarray(values, dtype=complex), -1)/values.size
    nx, ny = values.shape
    k, l = modes
    return discrete[np.ix_(k % nx, l % ny)]*window


def sample(coeffs, modes, shape):
    a = np.zeros(shape, dtype=complex)
    k, l = modes
    a[np.ix_(k % shape[0], l % shape[1])] = coeffs
    return transform(a, 1)


def pair_mean(array):
    a = array.ravel()
    while a.size > 1:
        a = (a[::2] + a[1::2])*0.5
    return a[0]


def angular_certificate():
    with np.load(Path(__file__).with_name("planar_graded_cell.npz")) as cell:
        density = cell["density"].astype(np.int64)
        quadrant = cell["quadrant"].astype(np.int64)
        tangent = cell["tangent"].astype(np.int64)
    nx, ny = density.shape
    assert (nx, ny) == quadrant.shape == tangent.shape == (128, 256)
    assert np.all((0 <= density) & (density <= 4096))
    assert density.sum() == 2048*density.size
    assert np.all((0 <= quadrant) & (quadrant < 4)) and np.max(abs(tangent)) <= 415
    # The ply symbol is a unit rational point via stereographic coordinates.
    q = (np.array([1, 1j, -1, -1j])[quadrant] *
         ((1000000-tangent*tangent) + 2000j*tangent)/(1000000+tangent*tangent))
    modes = np.arange(2-nx, nx-1), np.arange(2-ny, ny-1)
    k, l = modes
    window = jackson(nx)[:, None]*jackson(ny)[None, :]
    shape = 4*nx, 4*ny
    th = coefficients(density/4096, modes, window)
    theta = sample(th, modes, shape).real
    x, y = 26*k[:, None], 15*l[None, :]
    symbol = ((x*x - y*y) + 2j*x*y)/np.maximum(1, x*x+y*y)
    output = []
    for order in (1, 2):
        field = sample(th*(symbol if order == 1 else symbol*symbol), modes, shape)
        mean_ply = sample(coefficients(q if order == 1 else q*q, modes, window), modes, shape)
        assert max(np.max(abs(theta)), np.max(abs(mean_ply)), np.max(abs(field))) < 3
        values = (theta*abs(field)**2 + theta*(1-theta)**2
                  + 2*theta*(1-theta)*(field*np.conj(mean_ply)).real)
        output.append(4*pair_mean(values))
    allowance = 0.000001
    assert .028688 < output[0]-allowance < output[0]+allowance < .028691
    assert .982890 < output[1]-allowance < output[1]+allowance < .982893
    return output


def finite_sections():
    # One of the two angular sides is saturated throughout each half interval.
    d = F(1, 10000)
    assert 15*d/(1-d) + d + F(1711, 100000) < F(19, 1000)
    assert F(97,100)*(1+d)/(1+d*F(97,100)) < 1-F(28691, 10**6)
    assert F(1,2)*(1+d)/(1+d/2) < F(55,100)
    assert F(3,100) > F(28691, 10**6)
    assert 1-F(1711,100000)-d/2-15*d/(2*(1-d)) > F(982,1000)


def four_curve_widths():
    import sympy as sp
    from verify_planar_translation_comparison import projection
    d, u, r, v = sp.symbols("d u r v")
    a = (sp.S.One, sp.S.One)
    for h in (1, -1):
        b = (1+h*d, 1+d)
        lower = projection(a, b, 1+d*u, h == 1)
        upper = projection(b, a, 1+d*u, h == -1)
        def modulus(shift):
            return 1+d/2-d**2/(4*(1+d/2+shift))
        width = sp.factor(64*(modulus(upper)-modulus(lower))/d**3)
        difference = sp.factor((1-width).subs({d: r/(10000*(1+r)), u: v/(1+v)}))
        numerator, denominator = (sp.Poly(piece, r, v)
                                  for piece in sp.fraction(difference))
        if denominator.eval({r: 1, v: 1}) < 0:
            numerator, denominator = -numerator, -denominator
        assert min(numerator.coeffs()) > 0 and min(denominator.coeffs()) > 0


if __name__ == "__main__":
    print("Continuum angular statistics", *angular_certificate())
    finite_sections()
    four_curve_widths()
