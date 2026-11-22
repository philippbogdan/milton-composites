"""Certified finite-contrast bulk and shear of half-volume three-dimensional laminates."""

from fractions import Fraction as F
from functools import cache
from math import ceil, floor

import numpy as np
import sympy as sp

from attainable import GRAM, IDENTITY, coordinates, rotation
from finite_staircase_sections import shear_shift, shifted
from spatial_nested_coatings import SPLIT_SHELL_GRAINS, fiftyfold_lower, mix_boxes
from verify_bounds import TENSORS
from verify_compensated_coating import PARTNER
from verify_refined_hexagon_elasticity import fixed_point_layer, integer_tensor, physical_tensor
from verify_spatial_nested_coatings import phase

X, Y, Z = (1, 0, 0), (0, 1, 0), (0, 0, 1)
XY, XZ = (1, 1, 0), (1, 0, 1)
TARGET = F(3, 8)
STANDARD = (F(1, 2), F(41, 50), F(19, 80), F(1, 4), F(39, 100), F(7, 24), (13, 13, 14))
HORIZONTAL = (F(537, 1000), F(847, 1000), F(279, 1000), F(119, 500),
              F(283, 1000), F(591, 2000), (43, 43, 46))
SWAP = sp.ImmutableMatrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
TO_X = sp.ImmutableMatrix(rotation(1, 0, 1))
TO_Y = sp.ImmutableMatrix(rotation(0, 0, -1))
TILES = (
    # Left and right n in millionths, pre-shell B fraction h in ten-millionths.
    (4000, 11207, 4476746), (11207, 14772, 4444575), (14772, 16599, 4428815),
    (16599, 17550, 4420702), (17550, 18049, 4416466), (18049, 18312, 4414239),
    (18312, 18451, 4413065), (18451, 18525, 4412443), (18525, 18564, 4412113),
    (18564, 18585, 4411938), (18585, 18596, 4411845), (18596, 18600, 4411795),
)


def planar_probe(n):
    return (43*n+1)/(21*n+23)


@cache
def rotation_change(orientation):
    cols = [coordinates(orientation.T*e*orientation) for e in TENSORS]
    change = sp.Matrix.hstack(*cols)
    assert change.T*GRAM*change == GRAM
    den = sp.ilcm(*(x.q for x in change))
    nums = np.array([[int(den*x) for x in row] for row in change.tolist()], dtype=object)
    return nums, int(den)


@cache
def from_quaternion(q):
    w, x, y, z = q
    return sp.ImmutableMatrix([[w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
                               [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
                               [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]])/sum(i*i for i in q)


def rotate_bound(array, orientation, sign):
    nums, den = rotation_change(orientation)
    num = nums.T@array@nums
    if den == 1:
        return num
    divisor = den*den
    result = (2*num+divisor)//(2*divisor)
    for i in range(6):
        result[i, i] += 3*sign
    return result


def split_shell_tensor(n, h, sign, recipe=STANDARD):
    """Direct rational-ply construction. Each grain carries its exact B fraction."""
    def mix(a, b, w, normal):
        assert 0 <= w <= 1
        return fixed_point_layer(a[0], b[0], w, normal, sign), w*a[1]+(1-w)*b[1]
    def turn(a, orient):
        return rotate_bound(a[0], orient, sign), a[1]
    def coat(core, matrix, weight, normal):
        grain, old = core, F(1)
        for direction in ((1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)):
            new = old-(1-weight)/4
            vec = tuple(i*j for i, j in zip(normal, direction))
            grain = mix(grain, matrix, new/old, vec)
            old = new
        assert grain[1] == weight*core[1]+(1-weight)*matrix[1]
        return grain
    a = integer_tensor(phase(sp.Rational(1, 10), sp.S.One), sign), F(0)
    b = integer_tensor(phase(sp.S.One, sp.Rational(n)), sign), F(1)
    r, s, g, j, split, w, final_normal = recipe
    high, low = h+(1-h)*r, h*s
    p, v = g*high, j*(1-low)
    first = mix(coat(b, a, p, XY), b, (1-high)/(1-p), Z)
    second = mix(coat(a, b, v, XY), a, low/(1-v), Z)
    raw = coat(first, second, (h-low)/(high-low), XY)
    assert raw[1] == h
    core = mix(turn(raw, TO_X), raw, F(1, 2), Y)
    q = F(1, 2)/(1-h)
    q1 = 1-split*(1-q)
    core = coat(core, b, q1, XZ)
    axial = mix(core, turn(core, SWAP), F(1, 2), Z)
    first = mix(turn(axial, TO_X), axial, 2*w, Y)
    second = mix(turn(axial, TO_Y), axial, 2*w, X)
    core = mix(first, second, F(1, 2), Z)
    grain = coat(core, b, q/q1, final_normal)
    grain = turn(mix(grain, turn(grain, SWAP), F(1, 2), Z), TO_X)
    for quat, normal, weight in PARTNER:
        grain = mix(grain, turn(grain, from_quaternion(quat)), F(weight), normal)
    assert grain[1] == F(1, 2)
    return physical_tensor(grain[0])


def isotropic_trials(c, sign):
    """Reuss or Voigt bulk and shear for an isotropic assembly of the grain."""
    if sign < 0:
        assert all(c[:i, :i].det() > 0 for i in range(1, 7))
        s = c.inv()
        k = 1/IDENTITY.dot(s*IDENTITY)
        m = 5/(2*(sp.trace(GRAM*s)-1/(3*k)))
    else:
        k = IDENTITY.dot(c*IDENTITY)/9
        m = (sp.trace(GRAM.inv()*c)-3*k)/10
    return F(k), F(m)


def one_sided_trials(n, h, sign, recipe=STANDARD):
    return isotropic_trials(split_shell_tensor(n, h, sign, recipe), sign)


def grain_box(n, h, recipe=STANDARD):
    lo, ml = one_sided_trials(n, h, -1, recipe)
    hi, mu = one_sided_trials(n, h, 1, recipe)
    assert lo <= hi and ml <= mu
    return lo, hi, ml, mu


def ordinary_region(end=F(93, 5000)):
    """Scalar coatings supply the other sides of the continuous physical rectangles."""
    a = F(1, 10), F(1)
    def matrix_b(n):
        return shifted(F(1, 2), 1, a[0], 4*n/3), shifted(F(1, 2), 1, n, shear_shift(3, 1, n))
    k, m = matrix_b(end)
    assert k < F(1, 4)
    # At every n up to end the soft-matrix shear is below the moving planar shear.
    z = sp.Symbol('n')
    diff = sp.factor(planar_probe(z)-matrix_b(z)[1])
    for p in sp.fraction(diff):
        assert sp.Poly(p, z).count_roots(0, sp.Rational(end)) == 0
    assert diff.subs(z, 0) > 0

    # Low shear on 0<n<=1/250. Coat B with A, then add an exterior B shell.
    bmass = F(3, 8)
    q = F(1, 2)/(1-bmass)
    k0 = shifted(bmass, 1, a[0], F(4, 3))
    assert 1/(q/k0+1-q) > TARGET
    top = F(1, 250)
    m0 = shifted(bmass, top, 1, shear_shift(3, *a))
    assert shifted(q, m0, top, shear_shift(3, 1, top)) < F(1, 23)

    # Two high-shear materials. Their K's straddle [1/4,3/8] for this range.
    g = F(3, 10)
    q = F(1, 2)/(1-g)
    inner = shifted(g, a[0], 1, 4*end/3)
    assert shifted(q, inner, a[0], F(4, 3)) < F(1, 4)
    ma = shear_shift(3, *a)
    assert shifted(q, 0, 1, ma) > F(1, 8)
    assert shifted(F(1, 2), 1, a[0], F(4, 3)) > TARGET
    assert shifted(F(1, 2), 0, 1, ma) > F(1, 8) > planar_probe(end)


def contrast_sections():
    ordinary_region()
    old = 4000
    for left, right, height in TILES:
        assert left == old < right
        a, b = F(left, 10**6), F(right, 10**6)
        h = F(height, 10**7)
        kl, _ = one_sided_trials(a, h, -1)
        _, mu = one_sided_trials(b, h, 1)
        assert kl > TARGET and mu < planar_probe(a)
        old = right
    assert F(old, 10**6) == F(93, 5000)
    print('Continuous spatial rectangles through n=93/5000', flush=True)


def at_fiftyfold():
    n = F(1, 50)
    rows = [(TARGET, F('0.440549'), F('0.440552'), STANDARD),
            (F('0.3683'), F('0.422720'), F('0.422723'), HORIZONTAL)]
    for (k, h1, h2, recipe), expected in zip(rows, SPLIT_SHELL_GRAINS, strict=True):
        one, two = grain_box(n, h1, recipe), grain_box(n, h2, recipe)
        assert one[1] < k < two[0], (k, tuple(float(v) for v in (one[1], two[0])))
        grain = (k, F(floor(10**10*mix_boxes(k, one, two, True)), 10**10),
                 F(ceil(10**10*mix_boxes(k, one, two, False)), 10**10))
        assert grain == expected and fiftyfold_lower(k) <= grain[2]
        print('Exact-bulk ingredient', tuple(map(float, grain)), flush=True)
        assert grain[2] < (F('.08162145') if k == TARGET else planar_probe(n))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    at_fiftyfold()
    contrast_sections()
