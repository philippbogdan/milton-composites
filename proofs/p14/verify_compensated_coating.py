"""Construct an exact hydrostatic eigenvector with a nonuniform shell normal moment."""

from fractions import Fraction as F
from math import ceil, floor

import sympy as sp

from attainable import IDENTITY
from finite_staircase_sections import attainable_interval
from spatial_grain_pairs import mixture_trial
from spatial_nested_coatings import COMPENSATED_GRAINS
from verify_spatial_interior_target import (A, B, BULK, SHEAR, branched_recipe, coating_tree,
                                            distribute_axes, grain_trials)
from verify_spatial_nested_coatings import green, phase


VERTICAL = [
    ((1, 17, 19, 25), (-50, 49, -2), '12/25'), ((-1, 5, 9, 50), (35, 38, 50), '3/100'),
    ((24, -50, -38, 31), (-10, 3, 7), '39/100'), ((50, -31, -31, -22), (50, 37, 26), '23/50'),
    ((-22, -39, -50, -33), (5, -1, 0), '27/50'), ((50, 2, -47, -15), (1, -50, -17), '1/2'),
]
HORIZONTAL = [
    ((40, -31, 3, -50), (-3, 39, 50), '12/25'), ((-3, 5, -10, 6), (1, -50, 47), '17/50'),
    ((50, -21, -13, -47), (-21, -4, -50), '29/50'), ((-50, -15, 38, 20), (1, 50, 26), '53/100'),
    ((-12, 7, 50, 4), (-16, -25, -9), '51/100'), ((-3, -50, 12, -29), (-43, 9, -50), '1/2'),
]
# Rational rotations and shares from Fable's five-step polycrystal search and its
# seven final rotations. A zero share simply reorients the entire current grain.
PARTNER = [
    ((9, 65, -100, -21), (100, -61, 19), '529/1000'), ((17, 77, -96, -100), (-7, 98, -100), '461/1000'),
    ((100, 43, -93, -13), (23, -50, -9), '523/1000'), ((100, 40, -37, 16), (-100, -49, 3), '257/500'),
    ((100, 24, 19, 29), (-41, 100, 61), '0'), ((100, -89, 61, 18), (-3, -27, -50), '1/2'),
    ((28, 15, -83, 100), (100, -78, 93), '1/2'), ((37, 5, -63, 100), (41, 100, 95), '1/2'),
    ((9, -28, 50, 5), (33, -100, -6), '1/2'), ((33, 50, 15, 16), (-34, -43, -50), '1/2'),
    ((44, 61, -54, -100), (41, 50, -21), '1/2'), ((100, -7, -5, -87), (2, 20, 1), '1/2'),
]


def reflected_green(k, m, moment):
    """Four reflections of the unit normal with prescribed squared components."""
    longitudinal = k+4*m/3
    difference = 1/longitudinal-1/m
    p = sp.Matrix(moment)
    diagonal = sp.diag(*p)/m+difference*p*p.T
    shears = [(p[i]+p[j])/(4*m)+difference*p[i]*p[j] for i, j in ((0, 1), (0, 2), (1, 2))]
    return sp.diag(diagonal, *shears)


def compensated_shell(core, k, m, q):
    """An aligned core, isotropic matrix, and the unique feasible second normal moment."""
    k, m, q = map(sp.Rational, (k, m, q))
    matrix = phase(k, m)
    delta = core-matrix
    u = delta.inv()*IDENTITY
    assert u[3:, :] == sp.zeros(3, 1)
    longitudinal = k+4*m/3
    v = 3/((IDENTITY.T*u)[0]+(1-q)/longitudinal)
    p = longitudinal*(IDENTITY/v-u)[:3, :]/(1-q)
    assert sum(p) == 1 and min(p) >= 0
    gamma = reflected_green(k, m, p)
    coated = matrix+q*(sp.eye(6)+(1-q)*delta*gamma).inv()*delta
    bulk = k+q*v/3
    assert coated == coated.T and coated*IDENTITY == 3*bulk*IDENTITY
    return coated, bulk, p


def witness(h, vertical, partner=False):
    if vertical:
        parameters = (F(12, 25), F(17, 20), F(21, 100), F(1, 4))
        x, y, rotations = F(27, 80), F(42, 125), VERTICAL
    else:
        parameters = (F(1, 2), F(7, 8), F(1, 4), F(19, 80))
        x, y, rotations = F(13, 40), F(17, 50), HORIZONTAL
    if partner:
        x, y, rotations = F(331, 1000), F(67, 200), PARTNER
    core = distribute_axes(coating_tree(branched_recipe(h, parameters), h), (x, y, 1-x-y))
    assert core*IDENTITY != (IDENTITY.T*core*IDENTITY)[0]*IDENTITY/3
    q = F(1, 2)/(1-h)
    assert q*h+(1-q) == F(1, 2)
    grain, k, p = compensated_shell(core, 50, 1, q)
    box = grain_trials(grain, k, rotations)
    print(f'h={h} K={float(box[0]):.12f} M in [{float(box[1]):.11f},{float(box[2]):.11f}] '
          f'normal second moment {tuple(round(float(v), 6) for v in p)}', flush=True)
    return box


def checks():
    k, m = sp.Rational(50), sp.S.One
    for n in ((1, 1, 1), (3, 4, 0), (2, 3, 6)):
        p = sp.Matrix([sp.Rational(v*v, sum(i*i for i in n)) for v in n])
        assert reflected_green(k, m, p) == green(phase(k, m), n)
    recipes = [(F('0.44141'), F('0.44143'), BULK, True, False),
               (F('0.42174'), F('0.42176'), F('.36773'), False, False),
               (F('0.44140'), F('0.44142'), BULK, True, True),
               (F('0.42182'), F('0.42184'), F('.367765'), False, True)]
    for (h1, h2, target, vertical, partner), box in zip(recipes, COMPENSATED_GRAINS, strict=True):
        a, b = witness(h1, vertical, partner), witness(h2, vertical, partner)
        assert a[0] < target < b[0]
        unit = 10**10
        lo = F(floor(mixture_trial(target, a, b, True)*unit), unit)
        hi = F(ceil(mixture_trial(target, a, b, False)*unit), unit)
        assert (target, lo, hi) == box
        value = (F('.081830079') if partner else F('.081836002')) if vertical else SHEAR
        assert hi < value
        for scale, (first, second) in ((1, (A, B)), (5, (B, A))):
            phases = [tuple(scale*v for v in item) for item in (first, second)]
            least, greatest = attainable_interval(3, *phases, F(1, 2), scale*target, certified_cells=True)
            assert least < scale*value < greatest
        print('certified isotropic ingredient', target, lo, hi, float(hi), flush=True)


if __name__ == '__main__':
    checks()
