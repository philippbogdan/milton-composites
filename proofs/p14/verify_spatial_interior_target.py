"""Check the planar shear, the exact spatial four-test cut and a half-volume construction."""

from fractions import Fraction as F
from math import ceil, floor

import sympy as sp

from attainable import AXES, IDENTITY, layer, rotate, shear_trials
from finite_staircase_sections import (attainable_interval, full_bulk_shears, necessary_interval,
                                       shear_shift, shifted)
from planar_translation_vertices import inverse_shift
from spatial_four_tests import build_test, critical_polynomials, exact_four_test_fiber
from spatial_grain_pairs import mixture_trial, orthotropic_trials
from spatial_grain_shear import uniform_bulk_grain
from spatial_nested_coatings import FIFTYFOLD_GRAINS, fiftyfold_lower
from verify_spatial_nested_coatings import phase, reflected_coat


A = (F(1, 10), F(1))
B = (F(1), F(1, 50))
HALF, BULK, SHEAR = F(1, 2), F(3, 8), F(93, 1171)
K_MIN, K_MAX = F(172, 865), F(50, 113)
ROTATIONS = [
    ((-4, -3, 3, 0), (-4, 3, 0), HALF), ((-2, 3, -3, 0), (-3, -4, 2), HALF),
    ((2, 4, 2, 1), (0, -1, 0), HALF), ((1, 0, 1, -2), (-1, -2, -1), HALF),
]


def planar_and_spatial_sections():
    assert [shifted(HALF, A[0], B[0], m) for m in (B[1], A[1])] == [F(37, 190), F(13, 31)]
    assert [shifted(HALF, A[0], B[0], 4*m/3) for m in (B[1], A[1])] == [K_MIN, K_MAX]
    common = F(155, 2752), SHEAR
    assert full_bulk_shears(2, A, B, HALF) == (common, common)
    x = inverse_shift(HALF, A[0], B[0], BULK)
    y = inverse_shift(HALF, A[1], B[1], SHEAR)
    assert (x, y) == (F(17, 28), F(1, 21))
    assert all(build_test(name, A, B).accepts(x, y) for name in ("E", "L", "U", "S"))
    outer = exact_four_test_fiber(A, B, HALF, BULK)
    assert outer == (F(431799304421, 5997961890650), F(116606887183, 377038776663))
    low, high = necessary_interval(3, A, B, HALF, BULK)
    assert low < SHEAR < high and outer[0] < SHEAR < outer[1]
    for k in (BULK, F(39, 100)):
        for m in (F(1, 13), SHEAR):
            x = inverse_shift(HALF, A[0], B[0], k)
            y = inverse_shift(HALF, A[1], B[1], m)
            assert all(build_test(name, A, B).accepts(x, y) for name in ("E", "L", "U", "S"))
    for k in (K_MIN, BULK, K_MAX):
        assert attainable_interval(3, A, B, HALF, k)[1] > F(1, 8)
    assert F(37, 190) < BULK < F(39, 100) < F(13, 31)
    assert common[0] < F(1, 13) < SHEAR
    print("At K=3/8 the spatial four-test shear interval is", outer, flush=True)


def horizontal_cutoff():
    y = F(1, 21)
    tests = {name: build_test(name, A, B) for name in ("E", "L", "U", "S")}
    small, large = F(".39994376"), F(".39994378")
    x_min, x_lo, x_hi = (inverse_shift(HALF, A[0], B[0], k) for k in (K_MIN, small, large))
    for name, test in tests.items():
        assert test.accepts(x_min, y) and test.accepts(x_lo, y)
        assert test.accepts(x_hi, y) == (name != "L")
    # At fixed y the first mean diagonal is monotone. Only L can change in this
    # bracket. Its variable diagonal is the first, so interchange the two minors.
    test = tests["L"]
    left, right = sorted(test.mean_diagonal(x, y)[0] for x in (x_lo, x_hi))
    x = sp.Symbol("x")
    shift_poly = sp.Poly(31438125*x*x+99872160*x-99942166, x)
    unique = set()
    for poly in critical_polynomials(test, y, bulk_axis=True):
        if poly.count_roots(left, right):
            for root in poly.real_roots():
                if left <= root <= right:
                    candidate = 1/(9*(root-test.offset[0, 0]))
                    assert sp.simplify(shift_poly.eval(candidate)) == 0
                    unique.add(sp.radsimp(candidate))
    assert len(unique) == 1 and shift_poly.count_roots(x_lo, x_hi) == 1
    cap = unique.pop()
    assert F(17, 28) < cap < 1
    k = sp.Symbol("k")
    physical = sp.Poly(58144728475*k*k-58670693300*k+14164437106, k)
    assert sp.factor(physical.eval(shifted(sp.S.Half, A[0], B[0], x))
                     +6561*shift_poly.as_expr()/(20*x+11)**2) == 0
    assert physical.count_roots(0, large) == 1
    print("Largest four-test bulk at the target shear is", float(shifted(HALF, A[0], B[0], cap)),
          "with bulk shift", float(cap), flush=True)


def diagonal_recipe(first_share, second_share, fraction):
    diagonal, vertical = [([1, 1, 0], "1")], [([0, 0, 1], "1")]
    share = (fraction-second_share)/(1-first_share-second_share)
    return [(0, 1, first_share, diagonal), (1, 0, second_share, diagonal), (2, 3, share, vertical)]


def diagonal_grain(first_share=F(27, 200), second_share=F(3, 40), fraction=HALF):
    return coating_tree(diagonal_recipe(first_share, second_share, fraction), fraction)


def distribute_axes(raw, shares):
    swap = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
    axial = layer(raw, rotate(raw, swap), sp.S.Half, AXES[2])
    return uniform_bulk_grain(axial, False, axial_weights=shares, y_rotation=-1)


def uniform_dilation(raw):
    return distribute_axes(raw, (F(1, 3),)*3)


def rotated_trials(raw, rotations, *, shell_fraction=None, repeat_rotations=False):
    """Enclose an isotropic shear after the specified rational rotations and layers."""
    bulk = (IDENTITY.T*raw*IDENTITY)[0]/9
    grain = uniform_dilation(raw)
    if shell_fraction is not None:
        share = HALF/(1-shell_fraction)
        assert 0 < share <= 1 and share*shell_fraction+1-share == HALF
        grain = reflected_coat(grain, phase(50, 1), sp.Rational(share), [((1, 1, 1), "1")])
        bulk = shifted(share, bulk, F(50), F(4, 3))
        assert grain*IDENTITY == 3*bulk*IDENTITY
    return grain_trials(grain, bulk, rotations, repeat_rotations)


def grain_trials(grain, bulk, rotations, repeat_rotations=False):
    """Two-sided rational rounding at each layer of an exact hydrostatic eigengrain."""
    hydro = IDENTITY*IDENTITY.T
    proj = sp.eye(6)-hydro/3
    precision = 10**11
    def rounded(g, sign):
        # Each Cartesian entry is rounded to within 1/(2*precision). The
        # projected spectral error is at most 3/precision on the deviator.
        assert g*IDENTITY == 3*bulk*IDENTITY
        r = (g-bulk*hydro).applyfunc(lambda v: sp.floor(v*precision+sp.S.Half)/precision)
        return bulk*hydro+proj*r*proj+sign*3*proj/precision
    low, high = rounded(grain, -1), rounded(grain, 1)
    if repeat_rotations:
        low = rounded(uniform_dilation(low), -1)
        high = rounded(uniform_dilation(high), 1)
    for quaternion, normal, share in rotations:
        w, x, y, z = quaternion
        q = sp.Matrix([[w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
                       [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
                       [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]])/sum(i*i for i in quaternion)
        assert q.T*q == sp.eye(3) and q.det() == 1
        def step(g, sign):
            return rounded(layer(g, rotate(g, q), sp.Rational(share), sp.Matrix(normal)), sign)
        low, high = step(low, -1), step(high, 1)
    l, u = shear_trials(low, bulk)[0], shear_trials(high, bulk)[1]
    return F(bulk/50), F(sp.floor(l*precision/50), precision), F(sp.ceiling(u*precision/50), precision)


def simple_construction():
    grain = tuple(v/50 for v in orthotropic_trials(diagonal_grain(), False, (5, 50), (50, 1)))
    assert grain == FIFTYFOLD_GRAINS[1]
    soft_matrix_shear = F(3897, 60100)
    assert attainable_interval(3, A, B, HALF, K_MIN)[0] == soft_matrix_shear
    edge = K_MIN, soft_matrix_shear, soft_matrix_shear
    assert edge == FIFTYFOLD_GRAINS[0]
    assert mixture_trial(BULK, edge, grain, False) < F(".089160761")
    reached = F(".29095")
    assert mixture_trial(reached, edge, grain, False) < SHEAR
    for k in (K_MIN, reached, BULK):
        assert attainable_interval(3, A, B, HALF, k)[1] > F(".089161")
    print("Three reflected coatings give shear below .089160761 at K=3/8.", flush=True)


def rotated_construction():
    grain = rotated_trials(diagonal_grain(F(13, 100), F(7, 100)), ROTATIONS)
    assert grain == FIFTYFOLD_GRAINS[2]
    reached = F(".29387965")
    edge = FIFTYFOLD_GRAINS[0]
    assert mixture_trial(reached, edge, grain, False) < SHEAR
    assert mixture_trial(BULK, edge, grain, False) < F(".088510029")
    for scale in (1, 5):
        for a, b in ((A, B), (B, A)):
            p, q = [tuple(scale*v for v in phase) for phase in (a, b)]
            low, high = attainable_interval(3, p, q, HALF, scale*reached, certified_cells=True)
            assert low < scale*SHEAR < high
            low, high = attainable_interval(3, p, q, HALF, scale*BULK, certified_cells=True)
            assert low < scale*F(".088510029") < high
    print("The rotated coating certifies K=.29387965 at the target shear.", flush=True)


def shell_material(first, second, fraction):
    core = diagonal_grain(first, second, fraction)
    k, l, u = rotated_trials(core, ROTATIONS)
    q = HALF/(1-fraction)
    assert q*fraction+1-q == HALF
    t = shear_shift(3, *B)
    return (shifted(q, k, B[0], 4*B[1]/3),
            shifted(q, l, B[1], t), shifted(q, u, B[1], t))


def coating_tree(coats, fraction):
    """Rebuild an aligned coating tree and check its final composition."""
    layers = [(phase(5, 50), F(0)), (phase(50, 1), F(1))]
    for i, j, w, normal_law in coats:
        assert 0 <= i < len(layers) and 0 <= j < len(layers)
        inside, a = layers[i]
        matrix, b = layers[j]
        w = F(w)
        tensor = reflected_coat(inside, matrix, sp.Rational(w), normal_law)
        layers.append((tensor, w*a+(1-w)*b))
    raw, h = layers[-1]
    assert h == fraction and 0 < h < 1
    return raw


def branched_recipe(h, parameters=(F(12, 25), F(17, 20), F(21, 100), F(1, 4))):
    """Two chains of diagonal and axial plies at B fraction h."""
    upper, lower, first, second = parameters
    high, low = h+(1-h)*upper, h*lower
    b_inside = first*high
    a_inside = second*(1-low)
    diagonal = [((1, 1, 0), "1")]
    vertical = [((0, 0, 1), "1")]
    return [
        (1, 0, b_inside, diagonal), (2, 1, (1-high)/(1-b_inside), vertical),
        (0, 1, a_inside, diagonal), (4, 0, low/(1-a_inside), vertical),
        (3, 5, (h-low)/(high-low), diagonal),
    ]


def branched_core(h):
    return coating_tree(branched_recipe(h), h)


def branched_shell_material(h):
    return rotated_trials(branched_core(h), ROTATIONS, shell_fraction=h, repeat_rotations=True)


def shell_construction():
    recipes = [(F(3, 22), F(3, 55), F(9, 20)), (F(3, 22), F(3, 55), F(91, 200)),
               (F(17, 100), F(13, 250), F(3799, 10000))]
    unit = 10**10
    for recipe, box in zip(recipes, FIFTYFOLD_GRAINS[3:6], strict=True):
        k, l, u = shell_material(*recipe)
        assert (k, F(floor(unit*l), unit), F(ceil(unit*u), unit)) == box
    reached = F(".351665")
    assert fiftyfold_lower(reached) < SHEAR
    assert fiftyfold_lower(BULK) < F(".085161548")
    for scale in (1, 5):
        for a, b in ((A, B), (B, A)):
            p, q = [tuple(scale*v for v in phase) for phase in (a, b)]
            for k, m in ((reached, SHEAR), (BULK, F(".085161548"))):
                low, high = attainable_interval(3, p, q, HALF, scale*k, certified_cells=True)
                assert low < scale*m < high
    print("Pure-B shells reach K=.351665 at M=93/1171 and M=.085161548 at K=3/8.", flush=True)


def diagonal_shell_construction():
    recipes = [(F(1, 8), F(1, 32), h) for h in (F(4, 9), F(89, 200), F(169, 400))]
    recipes += [(F(27, 200), F(3, 200), h) for h in (F(329, 1000), F(33, 100))]
    for (a, b, h), box in zip(recipes, FIFTYFOLD_GRAINS[6:11], strict=True):
        raw = diagonal_grain(a, b, h)
        assert rotated_trials(raw, ROTATIONS, shell_fraction=h) == box
    for k, m in ((F(1, 3), F(".072304869")), (F(".3671"), SHEAR), (BULK, F(".082212476"))):
        assert fiftyfold_lower(k) < m
        low, high = attainable_interval(3, A, B, HALF, k, certified_cells=True)
        assert low < m < high
    print("Body-diagonal shells reach K=.3671 at M=93/1171 and M=.082212476 at K=3/8.", flush=True)


def deep_coatings():
    # Simplified versions of Fable's two C3 chains already reach below .075.
    a = F(43, 200)
    grains = []
    for b in (F(33, 100), F(1, 3)):
        coats = [(0, 1, a, [((1, 1, 0), "1")]),
                 (2, 0, b/(1-a), [((0, 0, 1), "1")]),
                 (3, 1, HALF/(1-b), [((1, 1, 1), "1")])]
        grains.append(rotated_trials(coating_tree(coats, HALF), ROTATIONS))
    trial = mixture_trial(F(1, 3), grains[1], grains[0], False)
    assert trial < F(".074894226")
    fractions = (F(113, 256), F(4179, 10000), F(4891, 10000))
    for h, box in zip(fractions, FIFTYFOLD_GRAINS[11:], strict=True):
        assert branched_shell_material(h) == box
    for k, m in ((F(".36731365"), SHEAR), (BULK, F(".081982445")), (F(39, 100), F(".089170966"))):
        assert fiftyfold_lower(k) < m
        for scale, (a, b) in ((1, (A, B)), (5, (B, A))):
            p, q = [tuple(scale*v for v in phase) for phase in (a, b)]
            low, high = attainable_interval(3, p, q, HALF, scale*k, certified_cells=True)
            assert low < scale*m < high
    print("Two coated chains reach K=.36731365 at M=93/1171 and M=.081982445 at K=3/8.", flush=True)


def intermediate_bulk_volume():
    z = sp.Symbol("z")
    for n, M, expected, limits in (
        (F(1,40),F(83,941),(F(2203,27670),F(237821,1672865)),(".53367",".27636")),
        (F(1,50),F(93,1171),(F(3897,60100),F(20106718,165455075)),(".38286",".16067")),
    ):
        # Inverse third-point shear shift for the low-shear phase (1,n).
        p, q = 1+9*z, (1-z)/sp.Rational(n)+z
        g = sp.factor(2*((21*q+2*p)/n+40*q*p)/(8*(6*q+7*p)+15/n))
        num = sp.Poly(sp.fraction(sp.cancel(g.diff(z)))[0],z)
        assert num.count_roots(0,1) == 0 and g.diff(z).subs(z,0) < 0
        m0 = shifted(HALF,F(1),n,1/F(g.subs(z,0)))
        assert m0 == expected[0]
        kmin = shifted(HALF,F(1),F(1,10),4*n/3)
        s0 = shear_shift(3,kmin,m0)
        D = 4*shifted(HALF,F(1),n,shear_shift(3,F(1),F(1)))/3
        for (d,h), limit in zip(((F(1,4),F(7,16)),(F(1,3),F(11,25))),limits,strict=True):
            X = inverse_shift(HALF,F(1),F(1,10),h)
            v = (3*X/4-n)/(1-n)
            mh = shifted(HALF,F(1),n,1/F(g.subs(z,v)))
            if h == F(7,16):
                assert mh == expected[1]
            a = (1/(m0+s0)-1/(M+s0))/(1/(m0+s0)-1/(mh+s0))
            b = ((1/(d+D)-1/(BULK+D))-a*(1/(d+D)-1/(K_MAX+D)))/(1/(d+D)-1/(h+D))
            assert 0 < a < 1 and F(limit) < b < F(limit)+F(1,100000)
            print(f"At n={n}, M={M}, at least {float(b):.8f} has {d}<K_i<{h}.")


if __name__ == "__main__":
    intermediate_bulk_volume()
    planar_and_spatial_sections()
    horizontal_cutoff()
    simple_construction()
    rotated_construction()
    shell_construction()
    diagonal_shell_construction()
    deep_coatings()
