"""Directed bounds on the weak-cubic energy of laminates of rotated periodic leaves."""

import argparse
import json
import math
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from verify_cubic_periodic import ENERGY_SCALE, IDX, SCALE, grid_dft, independent, mode_parts, roots, sinc_bounds
from verify_so2_trees import M_J, V_J


MULT = [24 // math.prod(math.factorial(key.count(i)) for i in range(3)) for key in IDX]
ISOTROPIC = [((i == j and k == l) + (i == k and j == l) + (i == l and j == k))*(SCALE//5)
             for i, j, k, l in IDX]


def norm2(coef):
    return F(sum(w*x*x for part in coef for w, x in zip(MULT, part)), SCALE**2)


def energy_line(coef, normal):
    first, second, nn = mode_parts(coef, normal)
    den = nn**2*SCALE**2
    return F(2*(nn*first-second), den), F(3*second, den)


def completion(mean, ratios, normal=None):
    """Certify a normal for the dilute rotation construction at each ratio."""
    if normal is None:
        normals = (n for n in product(range(-3, 4), repeat=3)
                   if next((i for i in n if i), 0) > 0 and math.gcd(*n) == 1)
    else:
        assert len(normal) == 3 and all(type(i) is int for i in normal) and any(normal)
        normals = [tuple(normal)]
    best = {r: (F(0), tuple(normal) if normal is not None else (1, 0, 0)) for r in ratios}
    for n in normals:
        a, b = energy_line(mean, n)
        for r in best:
            gain = F(5, 6)*max(0, a+b*r-F(720, SCALE))
            if gain > best[r][0]:
                best[r] = gain, n
    return best


def enclose(data, ratios):
    size, basis = data["size"], data["reciprocal_basis"]
    modes = [tuple(m) for m in data["positive_modes"]]
    assert type(size) is int and size >= 2 and "site_map" not in data
    assert len(basis) == 2 and all(len(n) == 3 and all(type(i) is int for i in n) for n in basis)
    assert independent(basis) and len(data["quaternions"]) == size**2
    assert modes and len(set(modes)) == len(modes)
    assert all(len(m) == 2 and all(type(i) is int for i in m) and next((i for i in m if i), 0) > 0 for m in modes)
    ratios = tuple(dict.fromkeys(map(F, ratios)))
    assert ratios and all(0 <= r <= F(1, 2) for r in ratios)
    ceiling = {r: max(a+3*r*b for a, b in zip(M_J, V_J)) for r in ratios}
    angles = roots(2*size)
    dft = grid_dft(data["quaternions"], size, 2, angles[::2])
    mean = ([a-b for a, b in zip(dft[0][0], ISOTROPIC)],)
    gains = completion(mean, ratios, data.get("reset_normal"))
    windows = sinc_bounds(size, max(abs(i) for m in modes for i in m), angles)
    energy_sums, loss_sums = dict.fromkeys(ratios, 0), dict.fromkeys(ratios, 0)
    for u, v in modes:
        weight = windows[u]*windows[v]
        if not weight:
            continue
        coef = dft[(u % size)*size+v % size]
        power = norm2(coef)
        normal = [u*i+v*j for i, j in zip(*basis)]
        a, b = energy_line(coef, normal)
        factor = ENERGY_SCALE*F(5, 3)*weight
        for r in ratios:
            q = a+b*r
            energy_sums[r] += math.floor(factor*max(0, q-F(720, SCALE)))
            loss_sums[r] += math.floor(factor*max(0, ceiling[r]*power-q-F(1080, SCALE)))

    result = {}
    for r in ratios:
        raw = F(energy_sums[r], ENERGY_SCALE)
        gain, normal = gains[r]
        upper = ceiling[r]-F(loss_sums[r], ENERGY_SCALE)
        assert raw+gain <= upper <= ceiling[r]
        result[r] = raw, gain, upper, normal
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tables', type=Path, nargs='*')
    parser.add_argument('--ratio', type=F, action='append', help='evaluate each table at this ratio')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[1]/'certs_so'
    tables = args.tables or [directory/'planar_r7_24_N128.json', directory/'planar_r9_20_N128.json']
    for path in tables:
        data = json.loads(path.read_text())
        for r, (raw, gain, upper, n) in enclose(data, args.ratio or [data['r']]).items():
            print(f'{path.name} r={r}, normal {n}')
            print(f'  internal energy >= {math.floor(raw*10**12)}/10^12')
            print(f'  added energy >= {math.floor(gain*10**12)}/10^12')
            print(f'  supremum for rotated copies in [{math.floor((raw+gain)*10**12)}, '
                  f'{math.ceil(upper*10**12)}] / 10^12', flush=True)
