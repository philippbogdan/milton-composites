"""Exact upper bounds on the weak-cubic energy of every planar texture."""

import math
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product


# Coordinates are the Cartesian components of a trace-free symmetric quartic
# with at most one z index. Taking traces reconstructs all other components.
FREE = [key for key in combinations_with_replacement(range(3), 4) if key.count(2) < 2]
KEYS = list(product(range(3), repeat=4))


@lru_cache(None)
def row(key):
    if key in FREE:
        return tuple(int(key == k) for k in FREE)
    x, y = (row(tuple(sorted(key[:-2]+(i, i)))) for i in (0, 1))
    return tuple(-a-b for a, b in zip(x, y))


def gram(rows):
    rows = list(rows)
    return [[sum(a[i]*a[j] for a in rows) for j in range(9)] for i in range(9)]


def combine(*terms):
    return [[sum(v*M[i][j] for v, M in terms) for j in range(9)] for i in range(9)]


def symbol_matrices():
    tensor = {k: row(tuple(sorted(k))) for k in KEYS}
    metric = gram(tensor.values())

    def contraction(index, degree):
        return gram(v for k, v in tensor.items() if k[:degree] == (index,)*degree)

    return metric, contraction(0, 1), contraction(0, 2), contraction(2, 1), contraction(2, 2)


def positive(matrix):
    """Sylvester criterion with positive-denominator integer elimination."""
    den = math.lcm(*(F(v).denominator for row_ in matrix for v in row_))
    a = [[int(den*v) for v in row_] for row_ in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                num = pivot*a[i][j]-a[i][k]*a[k][j]
                q, rem = divmod(num, previous)
                assert rem == 0
                a[i][j] = a[j][i] = q
        previous = pivot
    return True


def ceiling(r, lam, sigma, upper):
    G, X1, X2, Z1, Z2 = symbol_matrices()
    assert 0 <= r <= F(1, 2)
    slack = combine((upper, G), (-2, X1), (2-3*r, X2), (-lam, Z1), (-sigma, Z2))
    assert positive(slack)
    a0 = F(4, 7)*lam+F(12, 35)*sigma
    assert upper > a0
    return upper-lam/3-2*sigma/15+sigma**2/(525*(upper-a0))


EXAMPLES = [
    # r, lambda and sigma (denominator 10^9), upper (denominator 10^12).
    (F(1, 12), 47637456, -13393461, 620292676311),
    (F(1, 5), -20839600, 51351877, 671230774524),
    (F(7, 24), 81257684, -124019119, 763589799059),
    (F(9, 20), 401700010, -584132122, 958574912353),
]


def powers(p0, p2, odd, twice):
    # A_2(e_z) has eigenvalues 12/35, 2/7, 1/7, 0, 0 in the five orders.
    p1 = F(7, 2)*(twice-F(12, 35)*p0-p2/7)
    return (p0, p1, p2, odd-p1, 1-p0-p2-odd)


def material_powers(s):
    a, b, c = s
    assert min(s) >= 0 and a+b+c == 1
    z, w = a*b+b*c+c*a, a*b*c
    t = F(2, 5)-2*z
    p0 = F(175, 48)*t*t
    p2 = F(35, 3)*(z*z-3*w)
    odd = F(20, 3)*(z-4*z*z+6*w)
    return t, powers(p0, p2, odd, F(2, 15)+t/6)


def wave_powers(x, r, g):
    tensor = {k: sum(a*b for a, b in zip(x, row(tuple(sorted(k))))) for k in KEYS}
    norm = sum(v*v for v in tensor.values())
    once = sum(v*v for k, v in tensor.items() if k[0] == 0)
    twice_x = sum(v*v for k, v in tensor.items() if k[:2] == (0, 0))
    assert 2*once+(3*r-2)*twice_x == g*norm
    twice_z = sum(v*v for k, v in tensor.items() if k[:2] == (2, 2))
    p0 = F(35, 8)*tensor[2, 2, 2, 2]**2/norm
    dif = tensor[0, 0, 2, 2]-tensor[1, 1, 2, 2]
    p2 = F(7, 2*norm)*(dif*dif+4*tensor[0, 1, 2, 2]**2)
    odd = F(sum(v*v for k, v in tensor.items() if k.count(2) % 2), norm)
    return powers(p0, p2, odd, F(twice_z, norm))


def check_crossings():
    x = (0, -4, 0, 0, 0, 3, 0, 0, 0)
    y = (0, 0, -4, 0, 0, 0, 1, 0, 0)
    samples = [
        (F(1, 4), F(5, 7),
         [(F(10, 17), (7, 2, 1)), (F(45, 238), (9, 1, 0)),
          (F(117, 952), (4, 1, 1)), (F(95, 952), (8, 1, 1))],
         [(F(1, 30), x), (F(19, 30), y), (F(1, 3), (8, 0, 0, -4, 0, 0, 0, 3, 0))]),
        (F(1, 6), F(9, 14),
         [(F(18, 25), (4, 1, 1)), (F(2, 25), (1, 1, 0)), (F(1, 5), (1, 0, 0))],
         [(F(8, 21), y), (F(7, 15), (0, 0, 0, -1, 0, 0, 0, 1, 0)),
          (F(16, 105), (0, 0, 0, 0, -2, 0, 0, 0, 1))])]
    for r, g, materials, waves in samples:
        assert all(sum(a for a, _ in design) == 1 and min(a for a, _ in design) > 0
                   for design in (materials, waves))
        material = [(a, material_powers(tuple(F(v, sum(s)) for v in s))) for a, s in materials]
        wave = [(a, wave_powers(v, r, g)) for a, v in waves]
        assert sum(a*t for a, (t, _) in material) == 0
        assert all(sum(a*p[j] for a, (_, p) in material) == sum(a*p[j] for a, p in wave)
                   for j in range(5))
        print(f'r={r}: planar first and second marker moments admit energy {g}')


if __name__ == '__main__':
    for r, l, s, h in EXAMPLES:
        value = ceiling(r, F(l, 10**9), F(s, 10**9), F(h, 10**12))
        print(f'r={r}: planar energy <= {value} <= {math.ceil(value*10**12)}/10^12')
        if r == F(1, 12):
            contrast, delta, physical = F(1, 2000), F(3, 10000), F(17, 28)
            gap = 3*contrast**2/25*(physical/(1+delta)-value/(1-delta))
            assert gap > F(17, 10**12)
            print(f'finite-contrast planar shear excess >= {gap} > 17/10^12')
    check_crossings()
