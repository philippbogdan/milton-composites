"""Rational certificates for spatial coatings with aligned orthotropic constituents."""

import argparse
import csv
import json
import os
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import cache
from math import ceil, cos, floor, gcd, pi, sin
from pathlib import Path
from tempfile import NamedTemporaryFile

import sympy as sp

from attainable import AXES, GRAM, IDENTITY, coordinates, layer
from finite_staircase_sections import shifted
from spatial_grain_pairs import orthotropic_trials, phases
from spatial_nested_coatings import BOX_SCALE, mix_boxes, unpack_boxes


ARCHIVE = Path(__file__).with_name("spatial_nested_coatings.csv")
FIELDS = ("contrast", "ordering", "position", "side", "shear", "inner", "coating",
          "inner_boxes", "coating_boxes")
PRECISION = 10**12


@cache
def phase(k, m):
    hydro = IDENTITY*IDENTITY.T
    return k*hydro+2*m*(GRAM-hydro/3)


def green(matrix, normal):
    """Reflections preserve the normal block and each diagonal shear entry."""
    n = sp.Matrix(normal)
    jump = sp.Matrix.hstack(*(coordinates((e*n.T+n*e.T)/2) for e in AXES))
    tensor = jump*(jump.T*matrix*jump).inv()*jump.T
    return sp.diag(tensor[:3, :3], *(tensor[j, j] for j in range(3, 6)))


def reflected_coat(inside, matrix, share, law):
    assert 0 <= share <= 1 and sum(F(w) for _, w in law) == 1
    assert all(F(w) >= 0 and any(n) and len(n) == 3 for n, w in law)
    mean = sum((sp.Rational(w)*green(matrix, n) for n, w in law), sp.zeros(6))
    delta = inside-matrix
    result = matrix+share*(sp.eye(6)+(1-share)*delta*mean).inv()*delta
    assert result == result.T
    return result


def check_layer_formula():
    """Compare the rank-m formula to eight actual rank-one layers, including singular contrast."""
    a = sp.Matrix([2, -1, 1, 0, 0, 0])
    b = sp.Matrix([1, 2, -1, 0, 0, 0])
    outer = phase(2, 1)+a*a.T
    law = [([2, 1, 3], "2/5"), ([1, 3, 2], "3/5")]
    share = sp.Rational(3, 8)
    for inside in (phase(1, 3)+b*b.T, outer+b*b.T):
        old, grain = sp.S.One, inside
        for normal, mass in law:
            for sign in ((1,1,1), (-1,1,1), (1,-1,1), (1,1,-1)):
                n = sp.Matrix([a*s for a, s in zip(normal, sign)])
                new = old-(1-share)*sp.Rational(mass)/4
                grain = layer(grain, outer, new/old, n)
                old = new
        assert old == share and grain == reflected_coat(inside, outer, share, law)
    print("Explicit layer tensors agree for both full and singular contrast.", flush=True)


def check_opposed_midpoint():
    """Two balanced normal laws suffice for an explicit tenfold midpoint grain."""
    a, b = phase(10, 1), phase(1, 10)
    t = sp.Rational(791, 5108)
    fine = reflected_coat(b, a, t, [([0,0,1],"1/3"), ([1,1,0],"2/3")])
    s = sp.sqrt(2)
    coarse = reflected_coat(fine, b, 1/(2*(1-t)), [([0,s,1],"1/2"), ([s,0,1],"1/2")])
    k = sp.Rational(16126,4633)
    assert coarse*IDENTITY == 3*k*IDENTITY
    assert orthotropic_trials(coarse, True, (10,1), (1,10)) == (
        k, F("3.7150894695"), F("3.7151008274"))


def rounded(matrix):
    return matrix.applyfunc(lambda a: sp.floor(a*PRECISION+sp.S.Half)/PRECISION)


def grain_boxes(c, opposed, recipe):
    """Enclose bulk and one attainable shear for each hydrostatic loading route."""
    a, b = phases(c, opposed)
    grains = [(phase(*a), F(0), 0), (phase(*b), F(1), 0)]
    for i, j, weight, law in recipe["coats"]:
        assert 0 <= i < len(grains) and 0 <= j < len(grains)
        inner, fi, di = grains[i]
        matrix, fj, dj = grains[j]
        weight = F(weight)
        coated = reflected_coat(inner, matrix, sp.Rational(weight), law)
        grains.append((rounded(coated), weight*fi+(1-weight)*fj, 1+max(di, dj)))
    g, f, depth = grains[-1]
    assert f == F(1, 2) and recipe["route"] in ("Reuss", "Voigt")
    # Each exact Cartesian energy matrix is at least 2I for the normalized phases.
    error = F(3*depth, 2*PRECISION)
    boxes = []
    for reuss in (True, False):
        bulk, low, high = orthotropic_trials(g, reuss, a, b)
        boxes.append((floor(BOX_SCALE*bulk/(1+error)), ceil(BOX_SCALE*bulk/(1-error)),
                      floor(BOX_SCALE*low/(1+error)), ceil(BOX_SCALE*high/(1-error))))
    return boxes


def bulk_at(c, opposed, t):
    (a, _), (b, _) = phases(c, opposed)
    lo, hi = (shifted(F(1, 2), F(a), F(b), F(4*m, 3)) for m in (1, c))
    return lo+(hi-lo)*t


def certify(row):
    c, op = int(row["contrast"]), row["ordering"] == "opposed"
    k = bulk_at(c, op, F(row["position"]))
    upper = row["side"] == "upper"
    encoded, chosen = [], []
    for name in ("inner", "coating"):
        recipe = json.loads(row[name])
        boxes = grain_boxes(c, op, recipe)
        record = " ".join(str(v) for box in boxes for v in box)
        encoded.append(record)
        chosen.append(unpack_boxes(record)[recipe["route"] == "Voigt"])
    value = mix_boxes(k, *chosen, upper)
    unit = 10**9
    return F((floor if upper else ceil)(value*unit), unit), *encoded


def rational_recipe(candidate, scale=10**7):
    """Turn search coordinates into an explicit rational coating tree."""
    fam, topo, u = (candidate[name] for name in ("family", "topology", "U"))
    def frac(v):
        return F(round(v*scale), scale)
    def normal(v):
        t, p = (x*pi/2 for x in v)
        n = [round(scale*x) for x in (sin(t)*cos(p), sin(t)*sin(p), cos(t))]
        common = gcd(*n)
        return [x//common for x in n]
    def law(v):
        if len(v) == 2:
            return [[normal(v), "1"]]
        assert len(v) == 5
        w = frac(v[4])
        return [[normal(v[:2]), str(w)], [normal(v[2:4]), str(1-w)]]
    coats = []
    fractions = [F(0), F(1)]
    def coat(i, j, target, directions):
        x, y = fractions[i], fractions[j]
        assert x != y or x == target
        share = (target-y)/(x-y) if x != y else F(1)
        assert 0 <= share <= 1
        coats.append([i, j, str(share), law(directions)])
        fractions.append(target)
        return len(fractions)-1
    def fine(i, target, directions):
        return coat(i, 1-i, target, directions)
    def add_pure(i, pure, order, target, directions):
        return coat(pure, i, target, directions) if order == 0 else coat(i, pure, target, directions)
    def side(v, pure, target):
        return target+frac(v)*(1-target) if pure == 0 else frac(v)*target
    h = F(1, 2)
    if fam in ("L2", "T2"):
        i, c, order = topo
        n = 2 if fam == "L2" else 5
        one = fine(i, side(u[0], c, h), u[1:1+n])
        add_pure(one, c, order, h, u[1+n:])
    elif fam in ("L3", "T3"):
        i, j, order = topo
        n = 2 if fam == "L3" else 5
        one = fine(i, side(u[0], 0, h), u[2:2+n])
        two = fine(j, side(u[1], 1, h), u[2+n:2+2*n])
        coat(one if order == 0 else two, two if order == 0 else one, h, u[2+2*n:])
    elif fam == "C3":
        i, (c1, o1), (c2, o2) = topo
        mid = side(u[1], c2, h)
        one = fine(i, side(u[0], c1, mid), u[2:4])
        two = add_pure(one, c1, o1, mid, u[4:6])
        add_pure(two, c2, o2, h, u[6:8])
    elif fam == "B4":
        left, right, order = topo
        ends = []
        for (i, c, o), t, coords in ((left, side(u[0], 0, h), u[2:7]),
                                    (right, side(u[1], 1, h), u[7:12])):
            one = fine(i, side(coords[0], c, t), coords[1:3])
            ends.append(add_pure(one, c, o, t, coords[3:5]))
        coat(ends[order], ends[1-order], h, u[12:14])
    else:
        raise ValueError(f"Unknown coating family {fam}")
    return json.dumps({"route":candidate["route"], "coats":coats}, separators=(",", ":"))


def proposed_rows(directory):
    for c in (2, 10):
        for op in (False, True):
            a, b = phases(c, op)
            tag = f"n3_{a[0]}{a[1]}_{b[0]}{b[1]}_pairs.json"
            data = json.loads((directory/tag).read_text())
            for key, entry in data.items():
                j, side = key.split()
                row = dict(contrast=c, ordering="opposed" if op else "ordered",
                           position=str(F(int(j), 40)), side=side)
                yield row, entry


def import_one(item):
    row, entry = item
    for scale in (10**7, 10**10):
        row.update(inner=rational_recipe(entry["inner"], scale),
                   coating=rational_recipe(entry["coating"], scale))
        try:
            value, box1, box2 = certify(row)
        except ValueError:
            if scale == 10**10:
                raise
            continue
        row.update(shear=str(value), inner_boxes=box1, coating_boxes=box2)
        return row


def import_archive(directory, workers):
    old = {}
    def signature(row):
        return tuple(str(row[key]) for key in ("contrast", "ordering", "position", "side", "inner", "coating"))
    if ARCHIVE.exists():
        with ARCHIVE.open() as source:
            for row in csv.DictReader(source):
                if row.get("inner_boxes"):
                    old[signature(row)] = row
    jobs = []
    for row, entry in proposed_rows(directory):
        candidate = dict(row, inner=rational_recipe(entry["inner"]), coating=rational_recipe(entry["coating"]))
        if signature(candidate) not in old:
            jobs.append((row, entry))
    with ProcessPoolExecutor(workers) as pool:
        for row in pool.map(import_one, jobs):
            old[signature(row)] = row
    rows = sorted(old.values(), key=lambda r:(int(r["contrast"]), r["ordering"], F(r["position"]), r["side"]))
    with NamedTemporaryFile("w", dir=ARCHIVE.parent, newline="", delete=False) as output:
        temporary = Path(output.name)
        try:
            writer = csv.DictWriter(output, FIELDS, lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
            output.close()
            temporary.chmod(0o644)
            os.replace(temporary, ARCHIVE)
        finally:
            temporary.unlink(missing_ok=True)
    print("Certified", len(rows), "pairs.", flush=True)


def check_rows(workers):
    with ARCHIVE.open() as source:
        rows = list(csv.DictReader(source))
    positions = {(r["contrast"],r["ordering"],F(r["position"]),r["side"]) for r in rows}
    assert positions == {(str(c),order,F(i,40),side) for c in (2,10)
                         for order in ("ordered","opposed") for i in range(1,40)
                         for side in ("lower","upper")}
    assert len(rows) == len({tuple(r[key] for key in FIELDS[:4]+("inner","coating")) for r in rows})
    with ProcessPoolExecutor(workers) as pool:
        for row, cert in zip(rows, pool.map(certify, rows), strict=True):
            assert cert == (F(row["shear"]), row["inner_boxes"], row["coating_boxes"]), row
    print("Reproduced", len(rows), "certified pairs.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--import-pairs", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    check_layer_formula()
    check_opposed_midpoint()
    if args.import_pairs:
        import_archive(args.import_pairs, args.workers)
    else:
        check_rows(args.workers)
