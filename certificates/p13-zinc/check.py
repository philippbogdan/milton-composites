"""Independent exact checks of the laminate implementation and endpoint edge cases."""

import json
import sys
from fractions import Fraction as F
from math import lcm

import numpy as np

import inner
from evaluate import evaluate
from exclusions import DEV, HYDRO, SCALE, Template, local_comparisons, psd
from measurements import KEYS, corners, order_bounds

sys.path.insert(0, str(inner.ARCHIVE/"certs"))
import verify_inner_example as reference


def raw_checks():
    c = inner.constants([165, "31.1", 50, "61.8", "39.6"])
    axial = inner.grain(c, [0,0,1])
    q = [1,2,3,4]
    n = [row[2] for row in reference.quat_rot(q)]
    den = lcm(*(v.denominator for v in n))
    rotated = inner.grain(c, [int(v*den) for v in n])
    assert rotated.tolist() == reference.rotate(axial.tolist(), q)
    tied = inner.constants(["165.5","31.5","50.5","61.5","39.5"])
    for material,axis,g in ((c,[5,2,-7],inner.GRID),(tied,[0,0,1],1),(tied,[0,0,1],2)):
        exact = inner.grain(material,axis)*g
        nearest = np.array([[round(v) for v in row] for row in exact],dtype=object)
        pad = 0 if np.all(exact==nearest) else 3
        lower,upper = inner.grain_bounds(material,axis,g)
        assert np.array_equal(lower,nearest-pad*inner.IDENTITY)
        assert np.array_equal(upper,nearest+pad*inner.IDENTITY)
    # The archived independent implementation evaluates a full layer in Q.
    t = dict(axes=[[0,0,1],[int(v*den) for v in n]], normals=[[2,-1,3]],
             fractions=[4], denominator=7)
    low, high = inner.tree_bounds(c, t, inner.GRID)
    exact = np.array(reference.laminate(axial.tolist(), rotated.tolist(), F(4,7), t["normals"][0]))
    from energy_bounds import integer_matrix
    assert psd(integer_matrix(exact-low)[0]) and psd(integer_matrix(high-exact)[0])
    for is_reuss, k in zip((True,False), inner.hill_bulks(c)):
        t = inner.hill_tree(is_reuss)
        mats = [inner.grain(c,n).tolist() for n in t["axes"]]
        a, b = [reference.laminate(mats[i],mats[i+1],F(1,3),t["normals"][i//2]) for i in (0,2)]
        side = np.array(reference.laminate(a,b,F(1,2),t["normals"][2]))
        assert np.all(side@inner.TRACE == 3*k*inner.TRACE)
    assert psd(np.array([[0,0],[0,1]], dtype=object))
    assert not psd(np.array([[0,1],[1,1]], dtype=object))


def query(c, k):
    return evaluate({"stiffness":dict(zip(KEYS,c)), "bulk":k}, [], bins=2)


def edge_checks():
    iso = [100,40,40,100,30]
    r = query(iso, 60)
    assert all(list(map(F, pair)) == [30,30] for pair in r["uniform"].values())
    assert query(iso, 61)["status"] == "empty"
    collapsed = [130,50,60,120,45]
    assert query(collapsed, 80)["attainable_bulk_projection"] == ["80","80"]
    varying = [130,50,60,["119.9","120.1"],45]
    bulk = ["79.98","80.02"]
    crossing = query(varying,bulk)
    assert crossing["status"] == "feasible" and not crossing["all_stiffnesses_admit_entire_requested_band"]
    assert crossing["bulk_projection_common_to_all"] is None
    for a,b in crossing["over_all_measurements"].values():
        assert F(a) <= F(b)
    partition = evaluate({"stiffness":dict(zip(KEYS,varying)),"bulk":bulk},[],bins=2,
                         stiffness_splits=(1,1,1,2,1))
    assert partition["stiffness_cells"]==2 and partition["bulk_projection_common_to_all"] is None
    for name,old in crossing["over_all_measurements"].items():
        a,b = map(F,partition["over_all_measurements"][name])
        assert F(old[0])<=a<=b<=F(old[1])
    from measurements import read_problem
    from energy_bounds import integer_matrix
    box, _ = read_problem(json.loads((inner.ROOT/"examples/zinc_box.json").read_text()))
    v = corners(box)
    lo, hi = [inner.grain(c,[0,0,1]) for c in order_bounds(box,v)]
    for c in v:
        a = inner.grain(c,[0,0,1])
        assert psd(integer_matrix(a-lo)[0]) and psd(integer_matrix(hi-a)[0])


def growth_cover_check():
    from replay_box32 import refine_controlling_cells
    # The cells controlling the global extremes overlap. Several batches are
    # needed before all remaining coarse bounds certify the stopping test.
    cover = list(range(20))
    rows = [[(0,100-i,110+i,300)] for i in cover]
    complete = [[(0,90-i,120+i,300)] for i in cover]
    def dispatch(_, tasks):
        return [complete[i] for i,band,rectangles,old in tasks]
    used = refine_controlling_cells(cover,(65,67),[None]*len(cover),rows,dispatch)
    assert 4<len(used)<len(cover)
    for index,extreme in ((1,max),(2,min)):
        assert extreme(cell[0][index] for cell in rows)==extreme(cell[0][index] for cell in complete)


def translation_checks(path=inner.ROOT/"certificates/translations.json"):
    from energy_bounds import integer_matrix
    pack = json.loads(path.read_text())
    for name, domain in pack["domains"].items():
        box = tuple((F(a),F(b)) for a,b in zip(domain["lo"], domain["hi"]))
        vertices = corners(box)
        limits = order_bounds(box,vertices)
        centered = local_comparisons(box,vertices,limits)
        for row in (r for r in pack["templates"] if r["source"]==name):
            mlist = (local_comparisons(box,vertices,limits,inner.constants(row["compliance_reference"]))
                     if "compliance_reference" in row else centered)
            t = Template(row["eps"], row["eta"], row["coefficients"])
            assert t.q == tuple(map(F,row["macro"]))
            for mat in mlist:
                n, den = integer_matrix(np.kron(mat[t.eps],HYDRO)+np.kron(mat[t.eta],DEV))
                assert psd(t.den*n-den*t.num)
            x = max((3*F(k)/SCALE)**t.eps for k in domain["K"])
            a,b,d = t.q
            y = (d+b*b/(x-a))/5
            assert SCALE*(y if t.eta==1 else 1/y)/2 == F(row["bound_GPa"])


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--translations",type=Path,default=inner.ROOT/"certificates/translations.json")
    args = parser.parse_args()
    if not __debug__:
        sys.exit("run check.py with assertions enabled")
    raw_checks()
    edge_checks()
    growth_cover_check()
    translation_checks(args.translations)
    print("Passed independent rational rotation, integer grain rounding, laminate, two Hill identities, "
          "PSD pivots, isotropy, empty slice, fixed bulk, a subdivided box crossing fixed bulk, and all unscaled "
          "translation coefficients in their original domains.")
