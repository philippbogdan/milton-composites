"""Integer replay of Fable's larger trees and their exact-bulk mixtures with the earlier bank."""

import argparse
import json
import time
from fractions import Fraction as F
from pathlib import Path

from evaluate import decimal
from inner import ROOT, ZINC, anchors, archived_zinc_anchors, hill_bulks, read_trees, section
from measurements import certified_section, hill_shears, read_problem, slices


SOURCES = (
    ("selected64","inner.json"),
    ("deep256","search/deep256.json"),
    ("deep1024","search/deep1024.json"),
    ("growth","growth_trees.json.gz"),
)


def audit_anchors(c):
    ids, trees = [], []
    for label,path in SOURCES:
        source = read_trees(ROOT/"certificates"/path)
        ids.extend(f"{label}/{i}" for i in range(len(source)))
        trees.extend(source)
    rectangles = anchors(c,trees,matrix_grid=10**15,root_digits=12)
    ids.extend(f"Hill/{i}" for i in range(len(rectangles)-len(trees)))
    return dict(zip(ids,rectangles))


def interval(lo,hi,digits=8):
    return [decimal(lo,digits),decimal(hi,digits,True)]


def find_pair(points, k, name, ids):
    pts = [points[i] for i in ids]
    low, high, pairs = section(pts,(k,k),details=True)
    if name not in pairs:
        raise ValueError("no witness pair brackets the requested bulk")
    i,j,f = pairs[name]
    return {"host":ids[i],"core":ids[j],"core_fraction":interval(*f,12),
            "shear_bound_GPa":decimal(low,8,True) if name=="minimum" else decimal(high,8)}


def run(with_bands=False):
    from replay_box32 import local_floor, verify_forms, verify_point
    start = time.perf_counter()
    k = F(66)
    pts = audit_anchors(ZINC)
    baseline = [i for i in pts if not i.startswith("growth/")]
    minimum4096 = ["growth/0","growth/1"]
    maximum4096 = ["growth/2","growth/3"]
    minimum16384 = ["growth/4","growth/5"]
    masks = [("minimum_4096_pair","minimum",minimum4096),
             ("minimum_4096_with_earlier_bank","minimum",baseline+minimum4096),
             ("maximum_4096_pair","maximum",maximum4096),
             ("minimum_16384_pair","minimum",minimum16384),
             ("all_minimum","minimum",list(pts)),("all_maximum","maximum",list(pts))]
    stages = {label:find_pair(pts,k,side,ids) for label,side,ids in masks}
    pack = json.loads((ROOT/"certificates/measurement32.json").read_text())
    outer = verify_point(pack)
    lo,hi = F(outer["minimum"][0]),F(outer["maximum"][1])
    small,large = F(stages["all_minimum"]["shear_bound_GPa"]),F(stages["all_maximum"]["shear_bound_GPa"])
    if not lo<=small<=large<=hi:
        raise ArithmeticError("the exclusions and the exact-bulk witnesses disagree")
    result = {"units":"GPa","bulk":"66",
            "brackets":{"minimum":interval(lo,small),"maximum":interval(large,hi)},
            "included_in_slice":[decimal(small,8,True),decimal(large,8)],
            "widths_GPa":[decimal(small-lo,8,True),decimal(hi-large,8,True)],
            "growth_anchor_rectangles":{i:{"bulk":interval(*a[:2],12),"shear":interval(*a[2:],12)}
                                        for i,a in pts.items() if i.startswith("growth/")},
            "checks":stages}
    if with_bands:
        from exclusions import compile_bounds
        cell = tuple((v,v) for v in ZINC)
        at = compile_bounds(cell)
        extra = verify_forms(cell,(k,k),pack["point"])[-1]
        full = list(pts.values())+archived_zinc_anchors()
        h = hill_shears(ZINC)
        result["closed_bulk_bands"] = []
        bands = (((F(65),F(67)),8),((F("64.4"),F("67.3")),64),(hill_bulks(ZINC),64))
        for band,count in bands:
            widths = [F(0),F(0)]
            for sub in slices(band,count):
                l,u = at(sub)
                u = min(u,local_floor(extra,sub))
                a,b = certified_section(full,sub,h)
                if l>a or b>u:
                    raise ArithmeticError("an exclusion is inconsistent with a constructed point")
                widths = [max(widths[0],a-l),max(widths[1],u-b)]
            result["closed_bulk_bands"].append({"bulk":list(map(str,band)),"bins":count,
                "maximum_slice_widths_GPa":[decimal(v,8,True) for v in widths]})
    result["replay_seconds"] = round(time.perf_counter()-start,3)
    return result


def band_witness(job):
    side,c,band = job
    pts = audit_anchors(c)
    choose = min if side=="minimum" else max
    candidates = []
    for k in band:
        recipe = find_pair(pts,k,side,list(pts))
        candidates.append((F(recipe["shear_bound_GPa"]),dict(bulk=str(k),**recipe)))
    end = 3 if side=="minimum" else 2
    for i,(a,b,lo,hi) in pts.items():
        if band[0]<=a and b<=band[1]:
            value = pts[i][end]
            candidates.append((value,dict(anchor=i,bulk=interval(a,b,12),
                                          shear_bound_GPa=decimal(value,8,side=="minimum"))))
    v,w = choose(candidates,key=lambda x:x[0])
    return side,dict(stiffness=list(map(str,c)),witness=w,bound_GPa=decimal(v,8,side=="minimum"))


def measurement_witnesses(jobs):
    from concurrent.futures import ProcessPoolExecutor
    spec = json.loads((ROOT/"examples/zinc_box.json").read_text())
    box,band = read_problem(spec)
    soft = tuple(box[i][p] for i,p in enumerate((0,1,1,0,0)))
    hard = tuple(box[i][p] for i,p in enumerate((1,0,0,1,1)))
    tasks = [("minimum",soft,band),("maximum",hard,band)]
    start = time.perf_counter()
    if jobs==1:
        out = dict(map(band_witness,tasks))
    else:
        with ProcessPoolExecutor(max_workers=min(jobs,len(tasks))) as pool:
            out = dict(pool.map(band_witness,tasks))
    return {"units":"GPa","measurement_input":"examples/zinc_box.json",
            "upper_bound_on_infimum_minimum":out["minimum"],
            "lower_bound_on_supremum_maximum":out["maximum"],
            "replay_seconds":round(time.perf_counter()-start,3)}


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--box-witnesses",action="store_true",help="check admissible witnesses for the measurement extrema")
    p.add_argument("--bands",action="store_true",help="also cover the closed zinc bulk intervals")
    p.add_argument("--jobs",type=int,default=1,help="parallel workers for the two measurement witnesses")
    args = p.parse_args()
    if args.jobs<1:
        p.error("jobs must be positive")
    if args.box_witnesses and args.bands:
        p.error("choose the nominal bulk-band study or the uncertainty witness study")
    out = json.dumps(measurement_witnesses(args.jobs) if args.box_witnesses else run(args.bands),indent=2)+"\n"
    if args.output:
        args.output.write_text(out)
    print(out,end="")
