"""Attained planar shear sections from the certified general coating trees."""

import json
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from pathlib import Path

from finite_staircase_sections import at_bulk, shear_shift, shifted


@cache
def benchmark_rows():
    rows = {}
    path = Path(__file__).with_name('planar_branching_benchmarks.json')
    for record in json.loads(path.read_text()):
        a,b = map(tuple,record['phases'])
        f = 1-F(record['fraction_b'])
        rows.setdefault((a,b,f),[]).append(tuple(map(F,record['section'])))
    for (a,b,f),items in rows.items():
        for k,m in (a,b):
            bulk = shifted(f,*map(F,(a[0],b[0],m)))
            shear = shifted(f,F(a[1]),F(b[1]),shear_shift(2,F(k),F(m)))
            items.append((bulk,shear,shear))
        items.sort()
    return rows


def tree_section(a,b,f,bulk):
    a,b = tuple(map(F,a)),tuple(map(F,b))
    f,bulk = F(f),F(bulk)
    if a[1]>b[1]:
        a,b,f = b,a,1-f
    scale = a[1]
    key = (tuple(x/scale for x in a),tuple(x/scale for x in b),f)
    rows = benchmark_rows().get(key)
    if not rows:
        return None
    x = bulk/scale
    pos = bisect_left(rows,x,key=lambda row:row[0])
    if pos<len(rows) and rows[pos][0]==x:
        return tuple(scale*y for y in rows[pos][1:])
    if not 0<pos<len(rows):
        return None
    left,right = rows[pos-1],rows[pos]
    values = []
    for i,choose in ((1,min),(2,max)):
        one,two = (left[0],left[i]),(right[0],right[i])
        values.append(scale*choose(at_bulk(2,one,two,x),at_bulk(2,two,one,x)))
    return tuple(values)
