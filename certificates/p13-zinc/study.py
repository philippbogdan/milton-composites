"""Replay the zinc construction budgets or evaluate the 23 supplied family test matrices."""

import argparse
import json
import math
from fractions import Fraction as F
from pathlib import Path

from evaluate import decimal
from exclusions import compile_bounds
from inner import ROOT, ZINC, anchors, archived_zinc_anchors, constants, hill_bulks, read_trees
from measurements import certified_section, hill_shears


def row(points, outer, k, hill):
    lo, hi = outer((k,k))
    small, large = certified_section(points, (k,k), hill)
    if lo > small or large > hi:
        raise ArithmeticError("inconsistent certificate")
    return {"bulk":str(k), "minimum":[decimal(lo,8),decimal(small,8,True)],
            "maximum":[decimal(large,8),decimal(hi,8,True)],
            "widths":[decimal(small-lo,8,True),decimal(hi-large,8,True)]}


def budget(deep=False):
    k = F(66)
    at = compile_bounds(tuple((x,x) for x in ZINC))
    hill = hill_shears(ZINC)
    simple = [dict(axes=[[0,0,1]], normals=[], fractions=[], denominator=1, root_normal=[i,0,j])
              for i in range(5) for j in range(5) if math.gcd(i,j)==1]
    result = [{"stage":"fixed grain normals plus Hill anchors", "search_seconds":0,
               **row(anchors(ZINC,simple),at,k,hill)}]
    accumulated = []
    stages = [("trees64.json",30.171),("polished64.json",92.922),("near64.json",205.898)]
    if deep:
        cumulative = stages[-1][1]
        for name in ("deep256.json","deep1024.json"):
            meta = json.loads((ROOT/"certificates/search"/name).read_text())["search"]
            cumulative = round(cumulative+meta["seconds"],3)
            stages.append((name,cumulative))
    for name, seconds in stages:
        accumulated.extend(anchors(ZINC,read_trees(ROOT/"certificates/search"/name), include_hill=False))
        points = accumulated + anchors(ZINC,[])
        result.append({"stage":name, "search_seconds":seconds, **row(points,at,k,hill)})
    return result


def family(deep=False):
    data = json.loads((ROOT/"examples/family.json").read_text())
    trees = read_trees(ROOT/"certificates"/("inner_deep.json" if deep else "inner.json"))
    result = []
    for name, values in data.items():
        c = constants(values)
        kr, kv = hill_bulks(c)
        at = compile_bounds(tuple((x,x) for x in c))
        points = anchors(c,trees)
        if c==ZINC:
            points.extend(archived_zinc_anchors())
        hill = hill_shears(c)
        rows = {label:row(points,at,k,hill) for label,k in
                (("Reuss",kr),("midpoint",(kr+kv)/2),("Voigt",kv))}
        result.append({"name":name, "constants_GPa":values, "slices":rows})
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study",choices=("budget","family"))
    p.add_argument("--output",type=Path)
    p.add_argument("--deep",action="store_true",help="include the 256- and 1024-grain constructions")
    args = p.parse_args()
    result = budget(args.deep) if args.study=="budget" else family(args.deep)
    text = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end="")
