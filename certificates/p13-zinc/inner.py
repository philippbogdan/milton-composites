"""Exact inner certificates for transversely isotropic stiffnesses, in GPa."""

import gzip
import itertools
import json
import math
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "data/prior/milton-13-clean"
sys.path.insert(0, str(ARCHIVE))
from bulk_slice_computation import terminal_interval
from energy_bounds import positive_integer

# Raw energy on (E11,E22,E33,E23,E13,E12). Python integers in all matrix products.
BASIS = np.zeros((6, 3, 3), dtype=object)
for i, (p, q) in enumerate(((0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1))):
    BASIS[i, p, q] = BASIS[i, q, p] = 1
TRACE = np.array([1, 1, 1, 0, 0, 0], dtype=object)
METRIC = np.diag([1, 1, 1, 2, 2, 2]).astype(object)
IDENTITY = np.eye(6, dtype=int).astype(object)
GRID = 10**12
ZINC = tuple(map(F, ("165", "31.1", "50", "61.8", "39.6")))


def constants(values):
    if len(values) != 5:
        raise ValueError("expected five stiffness constants C11,C12,C13,C33,C44")
    c11, c12, c13, c33, c44 = map(lambda x: F(str(x)), values)
    if min(c44, c11-c12, c11+c12, c33) <= 0 or (c11+c12)*c33 <= 2*c13*c13:
        raise ValueError("the transversely isotropic stiffness must be positive definite")
    return c11, c12, c13, c33, c44


def hill_bulks(c):
    c11, c12, c13, c33, _ = c
    a = c11 + c12
    return ((a*c33 - 2*c13**2) / (a + 2*c33 - 4*c13),
            (2*a + 4*c13 + c33) / 9)


def spectral_floor(c):
    c11,c12,c13,c33,c44 = c
    s = c11+c12
    return min(c11-c12, 2*c44, (s*c33-2*c13**2)/(s+c33))


def vector(values):
    if len(values) != 3 or not all(type(x) is int for x in values) or not any(values):
        raise ValueError("each axis or normal must be a nonzero integer triple")
    return np.array(values, dtype=object)


@lru_cache(maxsize=32)
def grain_coefficients(c):
    den = math.lcm(*(v.denominator for v in c))
    c11, c12, c13, c33, c44 = (int(v*den) for v in c)
    twice_mu = c11 - c12
    alpha = c13 - c12
    four_beta = 4*c44 - 2*twice_mu
    gamma = c33 - c11 - 2*alpha - four_beta
    base = c12*np.outer(TRACE,TRACE) + twice_mu*METRIC
    return base, alpha, four_beta, gamma, den


def grain_integers(c, axis):
    # The dyad u tensor u has denominator n.n. All entries of the raw
    # rotated energy have a common denominator den*(n.n)^2.
    base, alpha, four_beta, gamma, den = grain_coefficients(tuple(c))
    n = vector(axis)
    nn = n @ n
    v = BASIS @ n
    p = v @ n
    cross = np.outer(TRACE, p)
    num = nn*nn*base + nn*(alpha*(cross+cross.T) + four_beta*(v@v.T)) + gamma*np.outer(p,p)
    return num, den*nn*nn


def grain(c, axis):
    num, den = grain_integers(c,axis)
    return num*F(1,den)


def grain_bounds(c, axis, grid, check_positive=True):
    num, den = grain_integers(c,axis)
    scaled = grid*num
    floor = scaled//den
    twice_rem = 2*(scaled-floor*den)
    nearest = floor+((twice_rem>den) | ((twice_rem==den) & (floor%2==1)))
    radius = 0 if not np.any(twice_rem) else 3
    lower = nearest - radius * IDENTITY
    if check_positive and not positive_integer(lower):
        raise ArithmeticError("stiffness enclosure lost positivity; increase the integer grid")
    return lower, nearest + radius * IDENTITY


def adjugate3(a):
    # The acoustic matrix is symmetric. Its columns of cofactors are its adjugate.
    x, y, z = a.tolist()
    def cross(u, v):
        return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
    c = cross(y, z)
    det = sum(i*j for i, j in zip(x, c))
    if det <= 0:
        raise ArithmeticError("non-positive acoustic determinant")
    return np.array([c, cross(z, x), cross(x, y)], dtype=object).T, det


def layer(left, right, n, num, den, sign, check_positive=True):
    if num == 0:
        return left
    if num == den:
        return right
    # Twice the raw rank-one-strain lift. The scale of this lift cancels.
    u = BASIS @ n
    u[:3] *= 2
    comp = den - num
    contrast = (left-right) @ u
    adj, det = adjugate3(u.T @ (num*left + comp*right) @ u)
    top = det*(comp*left + num*right) - (num*comp)*(contrast @ adj @ contrast.T)
    bot = den*det
    nearest = (2*top + bot) // (2*bot)
    radius = 0 if np.all(nearest*bot == top) else 3
    result = nearest + sign*radius*IDENTITY
    if sign < 0 and check_positive and not positive_integer(result):
        raise ArithmeticError("laminate enclosure lost positivity; increase the integer grid")
    return result


def tree_bounds(c, tree, grid):
    axes, normals = tree["axes"], tree["normals"]
    fractions, den = tree["fractions"], tree["denominator"]
    if not axes or len(axes) & (len(axes)-1) or len(normals) != len(axes)-1:
        raise ValueError("expected a complete binary laminate tree in bottom-up order")
    if (type(den) is not int or den <= 0 or len(fractions) != len(normals)
            or any(type(i) is not int or i < 0 or i > den for i in fractions)):
        raise ValueError("invalid laminate volume fractions")
    # The lower side can lose at most six grid units times I to rounding
    # at each level. A common lower bound t*W is preserved by lamination,
    # and W >= I. This test also covers the initial leaf rounding.
    levels = len(axes).bit_length()
    check_positive = spectral_floor(c)*grid <= 6*levels
    level = [grain_bounds(c, axis, grid, check_positive) for axis in axes]
    index = 0
    while len(level) > 1:
        nodes = []
        for left, right in zip(level[::2], level[1::2]):
            n, num = vector(normals[index]), fractions[index]
            nodes.append(tuple(layer(left[j], right[j], n, num, den, sign, check_positive)
                               for j, sign in enumerate((-1, 1))))
            index += 1
        level = nodes
    return tuple(a * F(1, grid) for a in level[0])


def hill_tree(reuss):
    # Rotate the first two-grain laminate through a half turn around e2+e3.
    return dict(axes=[[0,0,1], [1,0,0], [0,1,0], [1,0,0]],
                normals=([[1,0,1], [-1,1,0], [0,1,1]] if reuss else
                         [[0,1,0], [0,0,1], [1,0,0]]),
                fractions=[2,2,3], denominator=6)


def short_interval(lo, hi, digits=9):
    # Keep downstream interpolation fractions small. Both endpoints are outward.
    base = 10**digits
    scale = max(base, math.ceil(base / lo)) if lo > 0 else base
    return F(math.floor(lo*scale), scale), F(math.ceil(hi*scale), scale)


def anchors(values, trees, *, include_hill=True, matrix_grid=GRID, root_digits=9):
    """Rectangles (Klo,Khi,mulo,muhi) for attainable pairs in a fixed order."""
    c = constants(values)
    reuss, voigt = hill_bulks(c)
    eigen_floor = spectral_floor(c)
    result = []
    # Scale the grid so that it also resolves very soft materials. A failed
    # positive-definiteness check causes exact recomputation at finer spacing.
    def bounds(tree):
        grid = max(matrix_grid, math.ceil(F(matrix_grid, max(map(abs, c)))))
        while True:
            try:
                return tree_bounds(c, tree, grid)
            except ArithmeticError:
                grid *= 1024

    def terminal(matrices, normal, bulk=None):
        n = vector(normal)
        if bulk is None and reuss != voigt:
            k = short_interval(terminal_interval(matrices[0], n, hydro=True)[0]/3,
                               terminal_interval(matrices[1], n, hydro=True)[1]/3, root_digits)
            k = (max(reuss, k[0]), min(voigt, k[1]))
        else:
            k = (reuss if bulk is None else bulk,) * 2
        m = short_interval(max(eigen_floor, terminal_interval(matrices[0], n)[0])/2,
                           terminal_interval(matrices[1], n)[1]/2, root_digits)
        if k[0] > k[1] or m[0] > m[1]:
            raise ArithmeticError("inconsistent root bounds")
        return k + m

    for tree in trees:
        result.append(terminal(bounds(tree), tree["root_normal"]))
    if include_hill:
        for reuss_side, bulk in ((True, reuss), (False, voigt)):
            matrices = bounds(hill_tree(reuss_side))
            for normal in ([1,0,0], [0,1,0], [0,0,1]):
                result.append(terminal(matrices, normal, bulk))
    return result


def core_fraction(k, p, a, g):
    return (k-p)*(3*a+4*g) / ((a-p)*(3*k+4*g))


def interpolate(f, p, g, b):
    d = F(2, 5)*(1/g + 2/(3*p + 4*g))
    return g + f*(b-g)/(1 + (1-f)*d*(b-g))


def ordered_mix(host, core, kl, kh):
    if not ((host[1] <= kl and kh <= core[0] and host[1] < core[0])
            or (core[1] <= kl and kh <= host[0] and core[1] < host[0])):
        return None
    # f is linear fractional in each argument, hence extrema are at corners.
    f_values = [core_fraction(k, p, a, g) for k, p, a, g in itertools.product(
        {kl, kh}, set(host[:2]), set(core[:2]), set(host[2:]))]
    f_range = (min(f_values), max(f_values))
    # At fixed f the laminate is order preserving in both phase tensors.
    # At fixed tensors shear is monotone in f.
    lo = min(interpolate(f, host[0], host[2], core[2]) for f in f_range)
    hi = max(interpolate(f, host[1], host[3], core[3]) for f in f_range)
    return lo, hi, f_range


def section(points, bulk_interval, *, details=False):
    """A low and a high witness, uniformly for each K in the closed interval."""
    kl, kh = map(F, bulk_interval)
    if kl > kh or kl <= 0:
        raise ValueError("the bulk interval must be positive and ordered")
    low, high = None, None
    witnesses = {}
    def record(lo, hi, construction):
        nonlocal low, high
        if low is None or hi < low:
            low = hi
            witnesses["minimum"] = construction
        if high is None or lo > high:
            high = lo
            witnesses["maximum"] = construction

    for i, p in enumerate(points):
        if kl == kh == p[0] == p[1]:
            record(p[2], p[3], (i, i, (F(0),F(0))))
    for (i, host), (j, core) in itertools.permutations(enumerate(points), 2):
        mix = ordered_mix(host, core, kl, kh)
        if mix is not None:
            lo, hi, f_range = mix
            record(lo, hi, (i, j, f_range))
    return (low, high, witnesses) if details else (low, high)


def read_trees(path):
    path = Path(path)
    if path.suffix == ".gz":
        with gzip.open(path,"rt") as stream:
            return json.load(stream)["trees"]
    return json.loads(path.read_text())["trees"]


def archived_zinc_anchors():
    """Recheck the four archived zinc Hill preparations for exterior bulk queries."""
    sys.path.insert(0, str(ARCHIVE/"certs"))
    import verify_endpoint_example as v
    data = json.loads((ARCHIVE/"certs/endpoint_zinc.json").read_text())
    raw = [[F(*x) for x in row] for row in data["stiffness_raw"]]
    if raw != grain(ZINC,[0,0,1]).tolist():
        raise ValueError("archived Hill preparations refer to a different crystal")
    kr, kv = hill_bulks(ZINC)
    anchors_ = []
    v.CHECKS.clear()
    for tree in data["structures"]:
        side = tree["side"]
        k = kv if side == 1 else kr
        a = v.rotate(raw, v.quat_rot(tree["quat"]))
        a = v.pipe(v.twin(a,tree["axis"],F(*tree["theta"]),side),side)
        if [sum(row[:3]) for row in a] != [3*k,3*k,3*k,0,0,0]:
            raise ArithmeticError("archived Hill preparation failed")
        lo, hi = v.froot(a,tree["root_normal"],3*k)
        anchors_.append((k,k,lo/2,hi/2))
    if len(v.CHECKS) != 20 or not all(v.CHECKS):
        raise ArithmeticError("archived Hill jump conditions failed")
    return anchors_
