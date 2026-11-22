"""Integer stiffness enclosures for general spatial coating trees at the interior probe."""

import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

import sympy as sp

from finite_staircase_sections import shear_shift, shifted
from spatial_nested_coatings import INTERIOR_TREE_GRAINS, fiftyfold_lower, mix_boxes, mixture_trial
from verify_refined_hexagon_elasticity import fixed_point_layer, integer_tensor, physical_tensor
from verify_spatial_nested_coatings import phase
from verify_split_shell_interior import (from_quaternion, isotropic_trials, ordinary_region,
                                        planar_probe, rotate_bound)


def tree_material(recipe, n, sign, replace=None, fraction=F(1, 2), *, phases=None):
    """Evaluate every ply, preserving the two input phases and their exact fractions."""
    def rotate(tensor, q):
        return rotate_bound(tensor, from_quaternion(tuple(q)), sign)
    def layer(first, second, share, normal):
        return fixed_point_layer(first, second, share, tuple(normal), sign)
    if phases is None:
        phases = ((F(1, 10), 1), (1, n))
    pure = [integer_tensor(phase(*map(sp.Rational, moduli)), sign) for moduli in phases]
    result = evaluate_tree(recipe, pure, rotate, layer, fraction, replace)
    return isotropic_trials(physical_tensor(result), sign)


def evaluate_tree(recipe, pure, rotate, layer, fraction, replace=None):
    """Layer a prescribed pair of tensors along the tree, with exact phase fractions."""
    unit = recipe['unit']
    def finish(tensor, layers):
        for q, normal, mass in layers:
            tensor = layer(tensor, rotate(tensor, q), F(mass, unit), normal)
        return tensor
    a, b = (pure[0], F(0)), (pure[1], F(1))
    depth = recipe['depth']
    level = []
    for idx in range(2**(depth-1)):
        level.extend((b, a) if idx%2 else (a, b))
    it = iter(enumerate(recipe['nodes']))
    while len(level) > 1:
        new_level = []
        for (inner, gi), (outer, go) in zip(level[::2], level[1::2], strict=True):
            index, (mass, q, plies, layers, phase_plies) = next(it)
            if replace is not None and index == replace[0]:
                mass = replace[1]
            if mass is None:
                assert len(level) == 2 and gi != go
                share = (fraction-go)/(gi-go)
            else:
                share = F(mass, unit)
            assert 0 <= share <= 1
            tensor, rest = rotate(inner, q), F(1)
            assert sum(weight for _, weight in plies) == unit
            for normal, weight in plies:
                assert weight > 0 and any(normal)
                left = rest-(1-share)*F(weight, unit)
                if rest:
                    tensor = layer(tensor, outer, left/rest, normal)
                rest = left
            assert rest == share
            tensor, g = finish(tensor, layers), share*gi+(1-share)*go
            for number, normal, mass in phase_plies:
                pure_tensor, pure_fraction = (a, b)[number]
                w = F(mass, unit)
                tensor = layer(tensor, pure_tensor, w, normal)
                g = w*g+(1-w)*pure_fraction
            new_level.append((tensor, g))
        level = new_level
    tensor, actual_fraction = level[0]
    assert actual_fraction == fraction and next(it, None) is None
    return finish(tensor, recipe['finish'])


def tree_box(tree, n, replace=None):
    kl, ml = tree_material(tree, n, -1, replace)
    ku, mu = tree_material(tree, n, 1, replace)
    assert kl <= ku and ml <= mu
    return kl, ku, ml, mu


def fraction_sections(archive):
    """Reuss and Voigt trials for mixtures of neighboring fractions on a fixed shift pair."""
    t = sp.Symbol('t')
    def positive(value):
        num, den = sp.fraction(sp.cancel(value))
        for e in (num, den):
            p = sp.Poly(e, t)
            assert p.count_roots(0, 1) == 0
        assert (num/den).subs(t, 0) > 0
    def targets(f):
        return shifted(f, 1, F(1, 10), F(17, 28)), shifted(f, F(1, 50), 1, F(1, 21))
    plan = archive['fractions']
    assert plan[0][0] == 313 and plan[-1][0] == 513
    old = None
    for number, share in plan:
        f = F(number, 1000)
        kl, _ = tree_material(archive['vertical'], F(1, 50), -1, (4, share), f)
        _, mu = tree_material(archive['vertical'], F(1, 50), 1, (4, share), f)
        kl, mu = F(floor(kl*10**10), 10**10), F(ceil(mu*10**10), 10**10)
        if old is not None:
            g, kg, mg = old
            assert g < f
            target_k, target_m = targets(g+(f-g)*t)
            positive(1/((1-t)/kg+t/kl)-target_k)
            positive(target_m-((1-t)*mg+t*mu))
        old = f, kl, mu
    # Two high-shear materials whose bulks straddle the target throughout.
    f = (313+200*t)/1000
    kt, mt = targets(f)
    a, n, g = F(1, 10), F(1, 50), F(7, 10)
    sa, sb = shear_shift(3, a, 1), shear_shift(3, 1, n)
    ki, mi = shifted(g, 1, a, 4*n/3), shifted(g, n, 1, sb)
    positive(kt-shifted(f/g, ki, a, F(4, 3)))
    positive(shifted(f/g, mi, 1, sa)-mt)
    assert 4*n/3 < F(17, 28) < F(4, 3) and sb < F(1, 21) < sa
    print('Both dimensions attain shifts (17/28, 1/21) for every B fraction from .313 to .513.', flush=True)


def checks():
    archive = json.loads(Path(__file__).with_name('spatial_fiftyfold_tree.json').read_text())
    n = F(1, 50)
    k = F(3, 8)
    target = planar_probe(n)
    kl, ku, ml, mu = tree_box(archive['crossing'], n)
    assert F('.37509246') < kl <= ku < F('.37509252')
    assert F('.07914353') < ml <= mu < F('.07914376') < target
    for (key, left, right), expected in zip(
            [('vertical', 3586006, 3586020), ('horizontal', 3647545, 3647559)],
            INTERIOR_TREE_GRAINS, strict=True):
        bulk = expected[0]
        a = tree_box(archive[key], n, (4, left))
        b = tree_box(archive[key], n, (4, right))
        lower = F(floor(mix_boxes(bulk, a, b, True)*10**10), 10**10)
        upper = F(ceil(mix_boxes(bulk, a, b, False)*10**10), 10**10)
        assert (bulk, lower, upper) == expected and fiftyfold_lower(bulk) <= upper < target
        print('Physical exact-bulk ingredient', tuple(map(float, expected)), flush=True)
    # The proposed point lies strictly inside a spatial physical rectangle.
    assert mixture_trial(F('.3755'), *INTERIOR_TREE_GRAINS, False) < F('.07926') < target
    assert shifted(F(1, 2), 1, n, shear_shift(3, 1, n)) < F('.07926')
    # An upper bound on the physical minimum at the next, fortyfold probe.
    a = tree_box(archive['vertical'], F(1, 40), (4, 3428609))
    b = tree_box(archive['vertical'], F(1, 40), (4, 3428639))
    assert ceil(mix_boxes(k, a, b, False)*10**10) == 947250100
    # Every continuous segment uses one fixed two-phase geometry between its endpoints.
    end = F(20219, 10**6)
    ordinary_region(end)
    old = 1860000
    for left, right, share in archive['tiles']:
        assert left == old < right
        a, b = F(left, 10**8), F(right, 10**8)
        kl, _ = tree_material(archive['vertical'], a, -1, (4, share))
        _, mu = tree_material(archive['vertical'], b, 1, (4, share))
        assert kl > k and mu < planar_probe(a)
        old = right
    assert F(old, 10**8) == end
    # Both high-shear endpoints of the interpolation also straddle the new right bulk.
    assert shifted(F(1, 2), 1, F(1, 10), F(4, 3)) > INTERIOR_TREE_GRAINS[1][0]
    assert shifted(F(1, 2), 1, F(1, 10), 4*n/3) == F(172, 865)
    assert shifted(F(1, 2), 1, n, shear_shift(3, 1, n)) < target
    fraction_sections(archive)
    print('The fiftyfold point is attained in 3D. The continuous contrast range reaches', end, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    checks()
