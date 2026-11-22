"""Certified Fourier arithmetic for the periodic Cauchy operator at the reference annulus."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

import numpy as np

import certify_quarter_annulus as reference


UNIT = 1 << 125
WEIGHT_UNIT = 1 << 40
NU = F(33, 32)
SIGMA = 1 + F(1, 1 << 20)
CAP = 192
SMALL = 1 << 25


def ceildiv(n, d):
    return -((-n) // d)


@lru_cache(None)
def weight(n, strong=True):
    base = fourier_radius(strong)
    return ceildiv(WEIGHT_UNIT * base.numerator**n, base.denominator**n)


def fourier_radius(weighted):
    if isinstance(weighted, bool):
        return NU if weighted else SIGMA
    return weighted


def norm(coeff, weighted):
    return ceildiv(sum(abs(x) * weight(abs(i)+abs(j), weighted) for (i, j), x in coeff.items()),
                   WEIGHT_UNIT)


class Poly:
    """Real Laurent coefficients in (target,source) plus a Wiener-norm error ball."""

    def __init__(self, coeff, error=0, weighted=True):
        self.coeff = {key: x for key, x in coeff.items() if x}
        self.error = error
        self.weighted = weighted
        self.size = norm(self.coeff, weighted)

    def upper(self):
        return F(self.size + self.error, UNIT)

    def mid(self):
        return Poly(self.coeff, weighted=self.weighted)

    def inflate(self, radius):
        return Poly(self.coeff, self.error + ceildiv(radius.numerator*UNIT, radius.denominator),
                    self.weighted)

    def working(self, limit=None, weighted=False):
        assert fourier_radius(weighted) <= fourier_radius(self.weighted)
        if limit is None:
            return Poly(self.coeff, self.error, weighted)
        keep = {key: x for key, x in self.coeff.items() if max(map(abs, key)) <= limit}
        loss = norm({key:x for key,x in self.coeff.items() if key not in keep}, weighted)
        return Poly(keep, self.error + loss, weighted)

    def __add__(self, other):
        assert self.weighted == other.weighted
        out = self.coeff.copy()
        for key, x in other.coeff.items():
            out[key] = out.get(key, 0) + x
        return Poly(out, self.error + other.error, self.weighted)

    def __neg__(self):
        return Poly({k: -x for k, x in self.coeff.items()}, self.error, self.weighted)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        assert self.weighted == other.weighted
        out = {}
        for (i, j), x in self.coeff.items():
            for (k, l), y in other.coeff.items():
                key = (i+k, j+l)
                out[key] = out.get(key, 0) + x*y
        propagated = self.error*(other.size+other.error) + self.size*other.error
        return rounded_product(out, propagated, self.weighted)

    def scaled(self, factor):
        return self * scalar(factor, weighted=self.weighted)

    def swap(self):
        return Poly({(j, i): x for (i, j), x in self.coeff.items()}, self.error, self.weighted)

    def conjugate(self):
        return Poly({(-i, -j): x for (i, j), x in self.coeff.items()}, self.error, self.weighted)

    def differentiate(self, weighted=False):
        """w d/dw, from the stronger exponential weight to the working weight."""
        source = fourier_radius(self.weighted)
        # n exp(-a n) <= 1/(e a), log(source/radius) >= (source-radius)/source.
        assert 8*34*(source-fourier_radius(weighted)) > 3*source
        return Poly({(i,j): i*x for (i,j), x in self.coeff.items()}, 34*self.error, weighted)

    def project(self, exterior):
        return Poly({(i,j): x for (i,j), x in self.coeff.items() if (i < 0) == exterior},
                    self.error, self.weighted)

    def apply_kernel(self, density):
        """Constant coefficient in the source variable of K(w,v) density(v)."""
        assert self.weighted == density.weighted
        out = {}
        for (i,j), x in self.coeff.items():
            y = density.coeff.get((-j,0))
            if y:
                key = (i,0)
                out[key] = out.get(key, 0) + x*y
        propagated = self.error*(density.size+density.error) + self.size*density.error
        return rounded_product(out, propagated, self.weighted)


def rounded_product(raw, propagated, weighted):
    coeff = {}
    discarded = {}
    for key, x in raw.items():
        y = (x + UNIT//2) // UNIT
        if weighted is True and (max(map(abs, key)) > CAP or abs(y) < SMALL):
            y = 0
        if y:
            coeff[key] = y
        remainder = x - UNIT*y
        if remainder:
            discarded[key] = remainder
    return Poly(coeff, ceildiv(propagated + norm(discarded, weighted), UNIT), weighted)


def rational_poly(values, weighted=True):
    coeff = {}
    error = 0
    for key, value in values.items():
        value = F(value)*UNIT
        coeff[key] = value.numerator // value.denominator
        if value.denominator != 1:
            error += weight(sum(map(abs, key)), weighted)
    return Poly(coeff, ceildiv(error, WEIGHT_UNIT), weighted)


def scalar(lo, hi=None, weighted=True):
    if hi is None:
        hi = lo
    lower, upper = (UNIT*lo)//1, -((-UNIT*hi)//1)
    mid = (lower + upper)//2
    return Poly({(0,0): mid}, upper-mid, weighted)


def sqrt_bounds(x):
    n = isqrt((UNIT**2*x.numerator)//x.denominator)
    return F(n,UNIT), F(n+1,UNIT)


def inverse(poly):
    """An FFT suggests a Laurent polynomial. A Neumann bound certifies its inverse."""
    grid = 256
    # One-dimensional inputs retain only the target variable.
    width = grid if any(j for i,j in poly.coeff) else 1
    array = np.zeros((grid,width))
    for (i,j), x in poly.coeff.items():
        array[i % grid, j % width] += x/UNIT
    values = np.fft.ifft2(array) * (grid*width)
    guesses = np.fft.fft2(1/values).real / (grid*width)
    terms = {}
    for i,j in zip(*np.nonzero(abs(guesses) > 2.e-14)):
        k = int(i) if i <= grid//2 else int(i)-grid
        l = int(j) if j <= width//2 else int(j)-width
        terms[k,l] = int(float(guesses[i,j])*UNIT)
    guess = Poly(terms)
    defect = scalar(1) - poly*guess
    d = defect.upper()
    assert d < F(1,1000)
    return (guess + guess*defect).inflate(guess.upper()*d*d/(1-d))


def divided_difference(curve):
    """(gamma(v)-gamma(w))/(v-w) and its v d/dv derivative, with rational data."""
    terms = {}
    for n, c in curve.items():
        if n > 0:
            for i in range(n):
                terms[i,n-1-i] = c
        elif n < 0:
            for k in range(-n):
                terms[-1-k,n+k] = -c
    return rational_poly(terms), rational_poly({(i,j): j*x for (i,j), x in terms.items()})


def lattice_laurent_coefficients(first, order, count):
    """Use the differential equation for wp with the square or triangular symmetry."""
    if order not in (4, 6):
        raise ValueError("The Laurent recurrence requires square or triangular periods.")
    c = [reference.ZERO, first.scaled(order-1)]
    for j in range(2,count+1):
        products = sum((c[k]*c[j-k] for k in range(1,j)), reference.ZERO)
        c.append(products.scaled(F(6,(order*j-2)*(order*j-3)-12)))
    g = [scalar(0)]
    for j in range(1,count+1):
        c_j = c[j].scaled(F(1,order*j-1))
        center = c_j.coeff.get(0,0)
        g.append(scalar(F(center-c_j.error,reference.UNIT), F(center+c_j.error,reference.UNIT)))
    return g


def lattice_data(b, count):
    pi_lo, pi_hi = reference.pi_bounds()
    delta = scalar(sqrt_bounds(1/(4*pi_hi*b))[0], sqrt_bounds(1/(4*pi_lo*b))[1])
    return delta,lattice_laurent_coefficients(reference.lattice_g4(pi_lo,pi_hi),4,count)


def smooth_zeta(d, delta, g, order=4):
    """Regular zeta kernel for square or triangular periods, retaining the nearest poles."""
    if order not in (4, 6):
        raise ValueError("The pole and tail estimates use square or triangular periods.")
    p = delta*d
    size = p.upper()
    assert size < F(9,10)
    half_power = p
    for _ in range(1, order//2):
        half_power = p*half_power
    divisor = scalar(1)-half_power*half_power
    # Sparse multiplications by p keep the bivariate convolutions manageable.
    acc = scalar(0)
    for j in range(len(g)-1,0,-1):
        for _ in range(order):
            acc = p*acc
        acc = acc + (g[j]-g[j-1])
    for _ in range(order-1):
        acc = p*acc
    # On both lattices |G_(order*m)-G_(order*(m-1))| <= 24 * 4^(-(m-2)).
    m = len(g)
    tail = 24 * size**(order*m-1) / (4**(m-2)*(1-size**order/4))
    return -delta * (acc.inflate(tail) * inverse(divisor))


class Cauchy:
    def __init__(self, kernel):
        self.kernel = kernel

    def apply(self, values):
        result = []
        for j in (0,1):
            out = values[j].project(bool(j))
            for m in (0,1):
                out = out + self.kernel[j][m].apply_kernel(values[m])
            result.append(out)
        return result

    def working(self, limit, weighted=False):
        return Cauchy([[r.working(limit, weighted) for r in row] for row in self.kernel])


def annulus_geometry(a, u, v, order, lattice_coefficients):
    """Enclose the projection on both contours of a dihedrally symmetric reference."""
    b = 1-a*a+(sum(x*x for x in u)-sum(y*y for y in v))/2
    delta,g = lattice_coefficients(b,26)
    assert delta.upper() < F(39,100)
    radii,curves,positions,tangents = [],[],[],[]
    for mean, coeff in ((1,u),(a,v)):
        radius = {0:F(mean)}
        for j,c in enumerate(coeff,1):
            radius[order*j] = radius[-order*j] = c/2
        curve = {k+1:c for k,c in radius.items()}
        curves.append(curve)
        radii.append(rational_poly({(k,0):c for k,c in radius.items()}))
        positions.append(rational_poly({(k,0):c for k,c in curve.items()}))
        tangents.append(rational_poly({(k,0):k*c for k,c in curve.items()}))
    kernel = [[None,None],[None,None]]
    lattice = {}
    for j in (0,1):
        for m in (0,1):
            d = positions[m].swap()-positions[j]
            if (m,j) in lattice:
                reg = -lattice[m,j].swap()
            else:
                reg = smooth_zeta(d,delta,g,order)
            lattice[j,m] = reg
            tangent = tangents[m].swap()
            if m == j:
                divisor,numerator = divided_difference(curves[j])
                free = numerator*inverse(divisor)
            else:
                free = tangent*inverse(d)
            total = free + tangent*reg
            kernel[j][m] = -total if m else total
    return Cauchy(kernel),radii,tangents,b


def base_geometry():
    u,v = [[F(x,10**16) for x in arr] for arr in (reference.OUTER,reference.INNER)]
    return annulus_geometry(reference.A,u,v,4,lattice_data)
