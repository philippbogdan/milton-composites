"""Exact finite rank tests for quadratic and cubic null Lagrangians on harmonic quartics."""

import itertools
import random

import numpy as np


PRIME = 65521
# The three frequencies have components at most 14, and each evaluation point
# has 1-norm at most 6. Polynomial intermediates fit int64. A design row uses
# at most six products of three residues, bounded by 6*(PRIME-1)**3 < 2**63.
POINTS = np.array([(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1),
                   (0, 1, 1), (1, 2, 3), (2, -1, 1), (1, 2, 1)], dtype=np.int64)
RADII = (POINTS*POINTS).sum(axis=1)
INDICES = {k: np.array(list(itertools.combinations_with_replacement(range(9), k))).T
           for k in (2, 3)}


def vector(rng):
    return np.array([rng.randrange(-7, 8) for _ in range(3)], dtype=np.int64)


def polynomial(n, order, rng):
    # Values at nine integer points of real harmonic polynomials of angular
    # order 0, 1 or 2 about the integer normal n. Directions need no unit roots.
    h = POINTS@n
    nn = n@n
    if order == 0:
        return (35*h**4-30*nn*h*h*RADII+3*nn*nn*RADII**2) % PRIME
    a = np.cross(n, vector(rng))
    while not np.any(a):
        a = np.cross(n, vector(rng))
    v = POINTS@a
    if order == 1:
        return (v*(7*h**3-3*nn*h*RADII)) % PRIME
    w = POINTS@np.cross(n, a)
    transverse = (nn*v*v-w*w) % PRIME
    transverse = (transverse+rng.randrange(-5, 6)*v*w) % PRIME
    return ((7*h*h-nn*RADII)*transverse) % PRIME


def design_row(x, y, z=None):
    if z is None:
        a, b = INDICES[2]
        return (x[a]*y[b]+x[b]*y[a]) % PRIME
    a, b, c = INDICES[3]
    return ((x[a]*y[b]+x[b]*y[a])*z[c]+(x[a]*y[c]+x[c]*y[a])*z[b]
            +(x[b]*y[c]+x[c]*y[b])*z[a]) % PRIME


def rank_test(order, degree):
    rng = random.Random(1703+10*order+degree)
    size = INDICES[degree].shape[1]
    pivots = {}
    for sample in range(1, 4*size+1):
        n = vector(rng)
        if not np.any(n):
            continue
        x = polynomial(n, order, rng)
        if degree == 2:
            row = design_row(x, x)
        else:
            m = vector(rng)
            if not np.any(np.cross(n, m)):
                continue
            y, z = polynomial(m, order, rng), polynomial(-n-m, order, rng)
            row = design_row(x, y, z)
        for i in range(size):
            if row[i] == 0:
                continue
            if i in pivots:
                row = (row-row[i]*pivots[i]) % PRIME
            else:
                pivots[i] = row*pow(int(row[i]), -1, PRIME) % PRIME
                break
        if len(pivots) == size:
            return size, sample
    raise AssertionError(f'incomplete rank {len(pivots)} of {size}')


if __name__ == '__main__':
    assert all(PRIME % j for j in range(2, 256))
    for order, degree in itertools.product(range(3), (2, 3)):
        rank, samples = rank_test(order, degree)
        print(f'angular order {order}, degree {degree}: rank {rank} in {samples} samples mod {PRIME}')
