"""Certified shear endpoint enclosures for a transversely isotropic crystal or box."""

import argparse
import itertools
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from inner import ROOT, ZINC, anchors, archived_zinc_anchors, hill_bulks, read_trees, section
from measurements import (boxed_anchors, certified_section, common_bulks, corners, hill_shears, intersect,
                          order_bounds, read_problem, sample_materials, slices, stiffness_axes)
from exclusions import DEFAULT_TEMPLATES, compile_bounds


def decimal(x, digits, up=False):
    den = 10**digits
    z = (math.ceil if up else math.floor)(x*den)
    sign = "-" if z < 0 else ""
    a, b = divmod(abs(z), den)
    return f"{sign}{a}.{b:0{digits}d}"


def evaluate(problem, trees, bins=8, digits=8, template_path=DEFAULT_TEMPLATES, stiffness_splits=None):
    box, bulk = read_problem(problem)
    vertices = corners(box)
    possible = (min(hill_bulks(c)[0] for c in vertices), max(hill_bulks(c)[1] for c in vertices))
    band = intersect(possible, bulk)
    text_pair = lambda a,b: [decimal(a, digits), decimal(b, digits, up=True)]
    result = {"units": "GPa", "attainable_bulk_projection": list(map(str, possible)),
              "queried_bulk": list(map(str, bulk))}
    if band is None:
        return dict(result, status="empty")
    limits = order_bounds(box, vertices)
    common = common_bulks(box, vertices)
    result.update(status="feasible", admissible_measured_bulk=list(map(str, band)),
                  bulk_projection_common_to_all=None if common is None else list(map(str, common)),
                  all_stiffnesses_admit_entire_requested_band=(
                      common is not None and common[0] <= bulk[0] and bulk[1] <= common[1]))

    @lru_cache(maxsize=None)
    def get_anchors(c):
        points = anchors(c, trees)
        if c == ZINC and trees:
            interior = points[:len(trees)]
            if band[0] < min(p[1] for p in interior) or band[1] > max(p[0] for p in interior):
                points.extend(archived_zinc_anchors())
        return points
    points = boxed_anchors(limits, get_anchors)
    outer = compile_bounds(box, template_path)
    hills = hill_shears(limits[0])[0], hill_shears(limits[1])[1]

    def enclose(rectangles, interval, hill, outer_at):
        lo, hi = outer_at(interval)
        small, large = certified_section(rectangles, interval, hill)
        if lo > small or large > hi:
            raise ArithmeticError("inconsistent construction and exclusion certificates")
        return lo, small, large, hi

    bulk_bins = slices(band, bins)
    rows = [enclose(points, sub, hills, outer) for sub in bulk_bins]
    if stiffness_splits is not None:
        axes = stiffness_axes(box,stiffness_splits)
        counts = [len(axis) for axis in axes]
        result["stiffness_subdivisions_C11_C12_C13_C33_C44"] = counts
        result["stiffness_cells"] = math.prod(counts)
        if result["stiffness_cells"]>1:
            pieces = [[] for sub in bulk_bins]
            for cell in itertools.product(*axes):
                verts = corners(cell)
                projection = (min(hill_bulks(c)[0] for c in verts),max(hill_bulks(c)[1] for c in verts))
                if not intersect(projection,band):
                    continue
                low_mat,high_mat = order_bounds(cell,verts)
                rectangles = boxed_anchors((low_mat,high_mat),get_anchors)
                cell_hill = hill_shears(low_mat)[0],hill_shears(high_mat)[1]
                cell_outer = compile_bounds(cell,template_path)
                for sub,records in zip(bulk_bins,pieces):
                    overlap = intersect(sub,projection)
                    if overlap is not None:
                        records.append(enclose(rectangles,overlap,cell_hill,cell_outer))
            # Cover all feasible cells in a bulk bin, then intersect with the
            # independently proved whole-box result on the same bin.
            for j, covered in enumerate(pieces):
                if not covered:
                    raise ArithmeticError("stiffness partition missed an admissible bulk bin")
                a,b,c,d = rows[j]
                rows[j] = (max(a,min(r[0] for r in covered)), min(b,max(r[1] for r in covered)),
                           max(c,min(r[2] for r in covered)), min(d,max(r[3] for r in covered)))
            if any(a>b or c>d for a,b,c,d in rows):
                raise ArithmeticError("inconsistent stiffness-subdivision enclosure")
    lower, upper_min = min(r[0] for r in rows), max(r[1] for r in rows)
    lower_max, upper = min(r[2] for r in rows), max(r[3] for r in rows)
    result["uniform"] = {"minimum": text_pair(lower, upper_min), "maximum": text_pair(lower_max, upper)}
    inner_pair = [decimal(upper_min, digits, True), decimal(lower_max, digits)]
    result["included_in_every_slice"] = inner_pair if F(inner_pair[0]) <= F(inner_pair[1]) else None
    result["worst_certified_width_within_any_bulk_bin"] = {
        "minimum": decimal(max(r[1]-r[0] for r in rows), digits, True),
        "maximum": decimal(max(r[3]-r[2] for r in rows), digits, True)}
    result["bulk_bins"] = len(rows)
    if len(vertices) == 1 and band[0] == band[1]:
        _, _, witnesses = section(points, band, details=True)
        result["realizations"] = {
            side: {"host_index":i, "core_index":j, "core_fraction":text_pair(*f),
                   "host_bulk":text_pair(*points[i][:2]), "host_shear":text_pair(*points[i][2:]),
                   "core_bulk":text_pair(*points[j][:2]), "core_shear":text_pair(*points[j][2:])}
            for side, (i,j,f) in witnesses.items()}
        return result

    samples = []
    sample_records = []
    interior = []
    for c in sample_materials(box, vertices, band):
        portion = intersect(hill_bulks(c), band)
        at = outer if len(vertices) == 1 else compile_bounds(tuple((v,v) for v in c),template_path)
        rec = {}
        for k in sorted({*portion, sum(portion)/2}):
            r = enclose(get_anchors(c), (k,k), hill_shears(c), at)
            samples.append(r)
            rec[str(k)] = {"minimum": text_pair(*r[:2]), "maximum": text_pair(*r[2:])}
        sample_records.append({"stiffness_C11_C12_C13_C33_C44": list(map(str,c)), "at_bulk": rec})
        if stiffness_splits is not None:
            for i,p in enumerate(get_anchors(c)):
                if portion[0] <= p[0] <= p[1] <= portion[1]:
                    interior.append((c,i,p))
    if not samples:
        raise ArithmeticError("no admissible single-input witness for a nonempty band")
    extrema = {
        "infimum_minimum": (lower, min(r[1] for r in samples)),
        "supremum_minimum": (max(r[0] for r in samples), upper_min),
        "infimum_maximum": (lower_max, min(r[3] for r in samples)),
        "supremum_maximum": (max(r[2] for r in samples), upper),
    }
    if interior:
        extra = {}
        for key, ix, minimise in (("infimum_minimum",3,True),("supremum_maximum",2,False)):
            c,i,p = (min if minimise else max)(interior,key=lambda t:t[2][ix])
            a,b = extrema[key]
            if (minimise and p[ix]<b) or (not minimise and p[ix]>a):
                extrema[key] = (a,p[ix]) if minimise else (p[ix],b)
                extra[key] = {"stiffness_C11_C12_C13_C33_C44":list(map(str,c)),
                              "anchor":i,"bulk":text_pair(*p[:2]),"shear":text_pair(*p[2:])}
        if extra:
            result["interior_anchor_witnesses"] = extra
    if any(a>b for a,b in extrema.values()):
        raise ArithmeticError("inconsistent bounds on measurement extrema")
    result["over_all_measurements"] = {name:text_pair(*v) for name,v in extrema.items()}
    result["admissible_witness_inputs"] = sample_records
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path, help="JSON physical stiffnesses and bulk in GPa")
    p.add_argument("--refined",action="store_true",
                   help="use the deeper tree bank and four stiffness cells for a measurement box")
    p.add_argument("--trees", type=Path,action="append",help="use this rational tree bank; repeat to combine banks")
    p.add_argument("--translations", type=Path,help="override the selected rational translations")
    p.add_argument("--bulk", nargs="+", metavar="K", help="override bulk with one or two rational values in GPa")
    p.add_argument("--bins", type=int, default=8, help="bulk subdivisions for a measurement interval")
    p.add_argument("--stiffness-splits",type=int,nargs=5,metavar=("N11","N12","N13","N33","N44"),
                   help="refine box certificates on this many intervals in each stiffness coordinate")
    p.add_argument("--digits", type=int, default=8, help="outward decimal places")
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    if args.bins < 1 or args.digits < 1:
        p.error("bins and digits must be positive integers")
    try:
        problem = json.loads(args.input.read_text(), parse_float=F)
        if args.bulk:
            problem["bulk"] = args.bulk[0] if len(args.bulk) == 1 else args.bulk
        box,_ = read_problem(problem)
        refine_box = args.refined and any(a!=b for a,b in box)
        tree_files = args.trees or [ROOT/"certificates"/("inner_deep.json" if args.refined else "inner.json")]
        translations = args.translations or (ROOT/"certificates/translations_deep.json" if refine_box
                                              else DEFAULT_TEMPLATES)
        splits = args.stiffness_splits or ((1,2,2,1,1) if refine_box else None)
        trees = [t for path in tree_files for t in read_trees(path)]
        result = evaluate(problem, trees, args.bins, args.digits, translations, splits)
    except (KeyError, ValueError, ArithmeticError) as exc:
        p.exit(2, f"evaluation failed: {exc}\n")
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")
