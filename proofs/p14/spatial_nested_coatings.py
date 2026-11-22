"""Attained spatial shear sections from rational coatings of aligned grains."""

import csv
import json
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor
from pathlib import Path

from finite_staircase_sections import at_bulk, edge, shear_shift, shifted
from spatial_grain_pairs import interpolate_vertices, mixture_trial, phases, section_vertices


BOX_SCALE = 10**10


# Half by volume of (1/10,1) and (1,n), at exact bulk 3/8.
UPPER_PROBE_SHEARS = {
    F(1, 40): F(".3096406691"),
    F(1, 50): F(".3053325519"),
}


# Half-volume (1/10,1),(1,1/50), in units of the higher phase shear.
# The entries enclose one attained shear at the exact bulk of each material.
FIFTYFOLD_GRAINS = (
    (F(172, 865), F(3897, 60100), F(3897, 60100)),
    (F(211000795545971, 543821864859200), F(8951683647, 10**11), F(9044922619, 10**11)),
    (F(63679615754, 163860868625), F(2245410049, 25000000000), F(359278857, 4000000000)),
    (F(2644581955383892, 7063065283029895), F(849902763, 10**10), F(169986707, 2*10**9)),
    (F(59144866812598025, 157274361223302089), F(4273413, 5*10**7), F(170942743, 2*10**9)),
    (F(367563971163592591, 1045228637129503291), F(794152513, 10**10), F(2481803, 31250000)),
    (F(200444086690112, 534696844315745), F(128372639, 1562500000), F(8216196503, 10**11)),
    (F(938029191628147, 2500956298059271), F(1027955143, 12500000000), F(8223987643, 10**11)),
    (F(408365296835953, 1112624639216041), F(7939009967, 10**11), F(7939387671, 10**11)),
    (F(5396913191127265999, 16198820535019418179), F(3614000867, 5*10**10), F(7228185843, 10**11)),
    (F(17699769335985365, 53059330995441707), F(7233772107, 10**11), F(723395999, 10**10)),
    (F(284424960917416205615280179957523379611859, 758466452315514320236930734332620267544275),
     F(1639575621, 2*10**10), F(8198246241, 10**11)),
    (F(22616281033543030826339665007918124234254910917659, 61574006835980227837781162601369021941183433228859),
     F(7941169581, 10**11), F(3970777199, 5*10**10)),
    (F(13818814810063145724131169124701998406154582475761, 35431650252816866302257012275279087823993690906961),
     F(1114672121, 12500000000), F(891773887, 10**10)),
)

# Isotropic ingredients at prescribed bulks from a shell with a nonuniform second moment.
COMPENSATED_GRAINS = (
    (F(3, 8), F(102290491, 1250000000), F(409180009, 5000000000)),
    (F(36773, 100000), F(794180691, 10000000000), F(397094569, 5000000000)),
    (F(3, 8), F(818299487, 10000000000), F(163660157, 2000000000)),
    (F(73553, 200000), F(397095203, 5000000000), F(794191341, 10000000000)),
)

# The exterior shear-soft phase is split across two orientation scales.
SPLIT_SHELL_GRAINS = (
    (F(3, 8), F('0.0816212771'), F('0.0816214438')),
    (F('0.3683'), F('0.0794182630'), F('0.0794183857')),
)

# A branching general coating tree with pure-phase plies on internal nodes.
INTERIOR_TREE_GRAINS = (
    (F(3, 8), F('.0791026241'), F('.0791030028')),
    (F('.37603'), F('.0794177731'), F('.0794180882')),
)

# Four branching levels with independent pure-phase plies at internal nodes.
FOUR_LEVEL_GRAINS = (
    (F(3, 8), F('.0778925332'), F('.0778929346')),
    (F('.378'), F('.0793840218'), F('.0793842610')),
)

FIVE_LEVEL_GRAINS = (
    (F(3, 8), F('.0766023793'), F('.0766026736')),
    (F('.3799'), F('.0794121467'), F('.0794125013')),
)


def fiftyfold_lower(k):
    """An upper bound on the least shear from coatings at the prescribed bulk."""
    grains = (FIFTYFOLD_GRAINS + COMPENSATED_GRAINS + SPLIT_SHELL_GRAINS
              + INTERIOR_TREE_GRAINS + FOUR_LEVEL_GRAINS + FIVE_LEVEL_GRAINS)
    trials = [mixture_trial(k, core, coat, False)
              for core, coat in product(grains, repeat=2)
              if core[0] != coat[0] and min(core[0], coat[0]) <= k <= max(core[0], coat[0])]
    return min(trials, default=None)


def unpack_boxes(record):
    values = [F(int(x), BOX_SCALE) for x in record.split()]
    assert len(values) == 8
    return tuple(values[:4]), tuple(values[4:])


def mix_boxes(target, inner, matrix, upper, *, dimension=3):
    ka, Ka, a, A = inner
    kb, Kb, b, B = matrix
    if not (Ka <= target <= kb or Kb <= target <= ka):
        raise ValueError("The certified bulk boxes must straddle the prescribed bulk.")
    assert not ka <= target <= Ka or not kb <= target <= Kb
    beta = F(2*(dimension-1),dimension)
    shares = [(target-y)*(x+beta*m)/((x-y)*(target+beta*m))
              for x, y, m in product((ka, Ka), (kb, Kb), (b, B))]
    assert 0 <= min(shares) <= max(shares) <= 1
    inside, coat, k = (a, b, kb) if upper else (A, B, Kb)
    shift = shear_shift(dimension, k, coat)
    return (min if upper else max)(shifted(q, inside, coat, shift) for q in shares)


@cache
def archive():
    records = {}
    grains = {}
    with Path(__file__).with_name("spatial_nested_coatings.csv").open() as source:
        for row in csv.DictReader(source):
            key = int(row["contrast"]), row["ordering"] == "opposed", row["side"] == "upper"
            values = records.setdefault(key, {})
            t, m = F(row["position"]), F(row["shear"])
            values[t] = (max if key[2] else min)(m, values.get(t, m))
            boxes = grains.setdefault(key[:2], set())
            for name in ("inner_boxes", "coating_boxes"):
                boxes.update(unpack_boxes(row[name]))
    return records, grains


@cache
def paired_anchors(c, opposed):
    from verify_aligned_honeycomb_edge import attained_with_tiles
    a, b = phases(c, opposed)
    half = F(1, 2)
    former = section_vertices(c, opposed, half)
    left, right = former[0][0], former[-1][0]
    records, _ = archive()
    lows, highs = (records[c, opposed, side] for side in (False, True))
    positions = set(lows) | set(highs) | {(k-left)/(right-left) for k, _, _ in former}
    rows = []
    for t in sorted(positions):
        k = left+t*(right-left)
        lo, hi = interpolate_vertices(former, k)
        if t in (0, 1):
            matrix, core = (a, b) if t == 0 else (b, a)
            _, el, eh = edge(3, matrix, core, half, statistic=attained_with_tiles, certified_cells=True)
            lo, hi = min(lo, el), max(hi, eh)
        elif opposed:
            from spatial_opposed_sections import section as old_section
            el, eh = old_section(c, k)
            lo, hi = min(lo, el), max(hi, eh)
        elif c == 10:
            from spatial_tenfold_sections import section as old_section
            el, eh = old_section(k)
            lo, hi = min(lo, el), max(hi, eh)
        rows.append((k, min(lo, lows.get(t, lo)), max(hi, highs.get(t, hi))))
    return rows


@cache
def anchors(c, opposed):
    """Realize an additional rational bulk close to each individual grain."""
    base = paired_anchors(c, opposed)
    grid = {k:(lo, hi) for k, lo, hi in base}
    left, right = base[0], base[-1]
    _, grains = archive()
    unit = 10**9
    for box in grains[c, opposed]:
        ka, Ka, _, _ = box
        k, ref = (Ka, right) if ka+Ka <= left[0]+right[0] else (ka, left)
        if not left[0] < k < right[0]:
            continue
        baseline = grid.get(k)
        if baseline is None:
            baseline = interpolate_vertices(base, k)
        values = []
        for upper in (False, True):
            m = ref[1+int(upper)]
            remote = (ref[0], ref[0], m, m)
            val = mix_boxes(k, box, remote, upper)
            val = F((floor if upper else ceil)(unit*val), unit)
            values.append((max if upper else min)(val, baseline[int(upper)]))
        grid[k] = tuple(values)
    for k, lo, hi in branching_anchors().get((c, opposed), ()):
        old_lo, old_hi = grid.get(k, (lo, hi))
        grid[k] = (min(old_lo, lo), max(old_hi, hi))
    return [(k, *v) for k, v in sorted(grid.items())]


@cache
def branching_anchors():
    """Fixed-bulk sections certified by verify_spatial_branching_benchmarks.py."""
    records = {}
    path = Path(__file__).with_name('spatial_branching_benchmarks.json')
    for row in json.loads(path.read_text()):
        a, b = row['phases']
        key = (max(*a, *b), a[0] != a[1])
        records.setdefault(key, []).append(tuple(map(F, row['section'])))
    return records


@cache
def knots(c, opposed, upper):
    choose = max if upper else min
    values = {row[0]: row[2 if upper else 1] for row in anchors(c, opposed)}
    keys = []
    for k in sorted(values):
        keys.append(k)
        while len(keys) >= 3:
            a, b, d = keys[-3:]
            points = ((a, values[a]), (d, values[d]))
            direct = choose(at_bulk(3, *points, b), at_bulk(3, *points[::-1], b))
            if choose(direct, values[b]) != direct:
                break
            keys.pop(-2)
    return keys, values


def section(c, opposed, k):
    band = []
    for upper in (False, True):
        keys, values = knots(c, opposed, upper)
        index = bisect_left(keys, k)
        if index < len(keys) and keys[index] == k:
            band.append(values[k])
            continue
        if not 0 < index < len(keys):
            raise ValueError("Bulk lies outside the certified range.")
        a, b = keys[index-1:index+1]
        grains = ((a, values[a]), (b, values[b]))
        band.append((max if upper else min)(at_bulk(3, *grains, k), at_bulk(3, *grains[::-1], k)))
    return tuple(band)
