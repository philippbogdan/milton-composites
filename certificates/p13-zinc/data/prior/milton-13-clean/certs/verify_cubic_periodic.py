"""Certified finite Fourier lower bounds for the weak-cubic coefficient gamma."""

import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

from verify_so2_trees import IDX, comb, marker, qparts, quat_rot, tree_value


SCALE = 10**12
ENERGY_SCALE = 10**15
COMPONENT = {entry: j for j, entry in enumerate(IDX)}
PAIRS = tuple((k, l) for k in range(3) for l in range(k, 3))
COLUMNS = tuple(
    tuple(tuple(COMPONENT[tuple(sorted((i, j, k, l)))] for j in range(3)) for i in range(3))
    for k, l in PAIRS
)


def pi_bounds():
    def atan_bounds(inverse):
        x = Fraction(1, inverse)
        lower = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(16))
        return lower, lower + x**33 / 33

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return 16*a - 4*d, 16*b - 4*c


def roots(count):
    """Return fixed-point exp(-2 pi i j/count), error < 2/SCALE per coordinate."""
    pi_lo, pi_hi = pi_bounds()
    center = Fraction(3141592653589793, 10**15)
    assert max(abs(center-pi_lo), abs(center-pi_hi)) < Fraction(1, 10**15)
    assert Fraction(4**41, math.factorial(41)) + Fraction(1, 10**15) < Fraction(1, SCALE)
    values = []
    for i in range(count):
        j = i if 2*i <= count else i-count
        angle = -2*center*j/count
        cos, sin = Fraction(1), Fraction(0)
        term = Fraction(1)
        for degree in range(1, 41):
            term *= angle/degree
            if degree % 2:
                sin += (-1)**(degree//2) * term
            else:
                cos += (-1)**(degree//2) * term
        values.append((math.floor(SCALE*cos), math.floor(SCALE*sin)))
    return values


def marker_values(q):
    """15 independent components of sum_a (R e_a)^tensor4, rounded down."""
    assert len(q) == 4 and all(type(v) is int for v in q) and any(q)
    den = sum(v*v for v in q)
    rotation = [[int(den*v) for v in row] for row in quat_rot(q)]
    return [
        SCALE * sum(rotation[i][a]*rotation[j][a]*rotation[k][a]*rotation[l][a]
                    for a in range(3)) // den**4
        for i, j, k, l in IDX
    ]


def grid_dft(cells, size, dimension, weights):
    """Separable normalized DFT with integer arithmetic and floor after each axis."""
    values = [(marker_values(q), [0]*len(IDX)) for q in cells]
    for axis in range(dimension):
        stride = size**(dimension-axis-1)
        for block in range(0, len(values), size*stride):
            for offset in range(stride):
                positions = [block+offset+j*stride for j in range(size)]
                line = [values[pos] for pos in positions]
                for k, dest in enumerate(positions):
                    real = [0]*len(IDX)
                    imag = [0]*len(IDX)
                    for j, (re, im) in enumerate(line):
                        a, b = weights[(k*j) % size]
                        for i in range(len(IDX)):
                            real[i] += a*re[i] - b*im[i]
                            imag[i] += a*im[i] + b*re[i]
                    div = size*SCALE
                    values[dest] = ([v//div for v in real], [v//div for v in imag])
    return values


def mode_parts(coefficient, normal):
    """Integer contractions entering x*Tr(d^H Gamma d) for every ratio."""
    n0, n1, n2 = normal
    norm2 = n0*n0+n1*n1+n2*n2
    first = second = 0
    for (k, l), rows in zip(PAIRS, COLUMNS):
        multiplicity = 1 if k == l else 2
        for part in coefficient:
            v0, v1, v2 = (n0*part[i]+n1*part[j]+n2*part[h] for i, j, h in rows)
            first += multiplicity*(v0*v0+v1*v1+v2*v2)
            second += multiplicity*(n0*v0+n1*v1+n2*v2)**2
    return first, second, norm2


def sinc_bounds(size, limit, double_roots):
    """Lower bounds for sinc(pi*j/size)^2 for each one-dimensional frequency."""
    _, pi_hi = pi_bounds()
    bounds = {0: Fraction(1)}
    for j in range(1, limit+1):
        if j % size == 0:
            bound = Fraction(0)
        else:
            sine = max(0, abs(double_roots[j % (2*size)][1])-2)
            bound = (Fraction(sine*size, SCALE*j) / pi_hi)**2
        bounds[j] = bounds[-j] = bound
    return bounds


def independent(basis):
    def cross(u, v):
        return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

    uv = cross(*basis[:2])
    if len(basis) == 2:
        return any(uv)
    return sum(i*j for i, j in zip(uv, basis[2])) != 0


def grid_residues(site_map, size):
    """Discrete frequencies of a table indexed by site_map times the cell index."""
    for k in itertools.product(range(size), repeat=len(site_map)):
        yield tuple(sum(a*b for a, b in zip(k, column)) % size for column in zip(*site_map))


def certify_many(data, ratios):
    size = data["size"]
    basis = data["reciprocal_basis"]
    dimension = len(basis)
    cells = data["quaternions"]
    ratios = tuple(map(Fraction, ratios))
    modes = [tuple(v) for v in data["positive_modes"]]
    site_map = data.get("site_map", [[int(i == j) for j in range(dimension)] for i in range(dimension)])
    assert type(size) is int and size >= 2 and dimension in (2, 3)
    assert all(len(b) == 3 and all(type(v) is int for v in b) for b in basis)
    assert 1 <= len(site_map) <= dimension and len(cells) == size**len(site_map)
    assert all(len(b) == dimension and all(type(v) is int for v in b) for b in site_map)
    assert independent(basis)
    assert all(0 <= r <= Fraction(1, 2) for r in ratios) and modes and len(set(modes)) == len(modes)
    assert all(len(v) == dimension and all(type(i) is int for i in v)
               and next((i for i in v if i), 0) > 0 for v in modes)
    weights = roots(2*size)
    table_dft = grid_dft(cells, size, len(site_map), weights[::2])
    dft = dict(zip(grid_residues(site_map, size), table_dft))
    assert len(dft) == len(cells)
    sinc = sinc_bounds(size, max(abs(i) for v in modes for i in v), weights)
    totals = dict.fromkeys(ratios, 0)
    for mode in modes:
        weight = math.prod(sinc[i] for i in mode)
        if not weight:
            continue
        residue = tuple(i % size for i in mode)
        if residue not in dft:
            continue
        normal = [sum(mode[j]*basis[j][i] for j in range(dimension)) for i in range(3)]
        first, second, norm2 = mode_parts(dft[residue], normal)
        for r in totals:
            num, den = r.numerator, r.denominator
            energy = Fraction(2*den*norm2*first + (3*num-2*den)*second,
                              den*norm2**2*SCALE**2)
            lower = max(0, energy-Fraction(720, SCALE))
            # Both conjugate modes contribute, and the marker norm squared is 6/5.
            totals[r] += math.floor(Fraction(5, 3)*weight*lower*ENERGY_SCALE)
    return {r: Fraction(value, ENERGY_SCALE) for r, value in totals.items()}


def certify(data):
    ratio = Fraction(data["r"])
    return certify_many(data, [ratio])[ratio]


def check_laminate():
    q0, q1 = [1, 0, 0, 0], [3, 1, 2, 0]
    ratio = Fraction(7, 24)
    basis = [[1, 2, 3], [0, 1, 0], [0, 0, 1]]
    first, second = qparts(comb(marker(q0), marker(q1), 1, -1), basis[0])
    exact = Fraction(5, 24) * (2*first + (3*ratio-2)*second)
    for d in (2, 3):
        data = {
            "size": 2,
            "reciprocal_basis": basis[:d],
            "quaternions": [q0]*2**(d-1) + [q1]*2**(d-1),
            "r": str(ratio),
            "positive_modes": [[j]+[0]*(d-1) for j in range(1, 100, 2)],
        }
        lower = certify(data)
        assert 0 < exact-lower < exact/200
        data["quaternions"] = [q0]*2**d
        assert certify(data) == 0

    # Compare the compressed staircase table with its actual three-dimensional cell array.
    size = 3
    table = [[i+1, j+1, 1, i-j] for i, j in itertools.product(range(size), repeat=2)]
    sites = list(itertools.product(range(size), repeat=3))
    cubes = [table[((i+j) % size)*size+(i+k) % size] for i, j, k in sites]
    weights = roots(size)
    full = grid_dft(cubes, size, 3, weights)
    site_map = [[1, 1, 0], [1, 0, 1]]
    compressed = dict(zip(grid_residues(site_map, size), grid_dft(table, size, 2, weights)))
    zero = ([0]*len(IDX), [0]*len(IDX))
    for site, coefficient in zip(sites, full):
        for a, b in zip(coefficient, compressed.get(site, zero)):
            assert max(abs(x-y) for x, y in zip(a, b)) <= 160
    print("Constant textures, two- and three-dimensional laminates, and compressed cubic cells passed.")


def compare_trees():
    directory = Path(__file__).parent
    trees = json.loads((directory/"so2_trees.json").read_text())["trees"]
    right = Fraction(1, 2)
    lines = [tree_value(t) for t in trees]
    lines.extend([(Fraction(4, 7), Fraction(3, 7)), (Fraction(1, 2), Fraction(3, 4))])
    intervals = [
        (directory/"cubic_hex_7_24.json", Fraction(209208, 10**6), right),
        (directory/"fc_tex_a.json", Fraction(206207, 10**6), right),
        (directory.parent/"certs_so/planar_r1_5_N64.json", Fraction(200876, 10**6), Fraction(21, 100)),
        (directory.parent/"certs_so/planar_r7_24_N128.json", Fraction(205342, 10**6), right),
    ]
    for path, left, end in intervals:
        texture = json.loads(path.read_text())
        bounds = certify_many(texture, [0, right])
        intercept = bounds[0]
        slope = (bounds[right]-intercept)/right
        for r in (left, end):
            assert intercept+slope*r > max(a+b*r for a, b in lines)
        print(f"{path.name} dominates {len(trees)} recorded trees and both analytic lines on [{left}, {end}].")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check-laminate"]:
        check_laminate()
        sys.exit(0)
    if sys.argv[1:] == ["--compare-trees"]:
        compare_trees()
        sys.exit(0)
    paths = sys.argv[1:] or [Path(__file__).with_name(name) for name in (
        "cubic_voxel_7_24.json", "cubic_periodic.json", "cubic_hex_7_24.json", "fc_tex_a.json")]
    for path in paths:
        data = json.loads(Path(path).read_text())
        print(Path(path).name)
        for r, bound in certify_many(data, [data["r"], *data.get("also_evaluate", [])]).items():
            print(f"r={r}  gamma >= {bound}  ({math.floor(10**9*bound)}/10^9)")
