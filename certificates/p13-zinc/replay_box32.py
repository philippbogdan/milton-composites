"""Independent rational replay of the finer, 32-cell zinc measurement certificate."""

import argparse
import gzip
import itertools
import json
import time
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np

from inner import ROOT, ZINC, anchors, constants, hill_bulks, read_trees, section
from check_quadratic import verify as verify_moments
from evaluate import decimal
from exclusions import DEV, HYDRO, SCALE, Template, blocks, compile_bounds, local_comparisons, psd
from measurements import boxed_anchors, common_bulks, corners, order_bounds, read_problem, slices, stiffness_axes
from replay import replay
from energy_bounds import WORDS, integer_matrix


def local_floor(form, band):
    eps,eta,(a,b,d) = form
    x = max((3*k/SCALE)**eps for k in band)
    if x<=a:
        raise ValueError("fixed proof requires a positive Schur denominator")
    y = (d+b*b/(x-a))/5
    if y<=0:
        raise ValueError("fixed proof requires a positive shear floor")
    return SCALE*(y if eta==1 else 1/y)/2


def verify_forms(cell, band, record):
    domain = tuple((F(a),F(b)) for a,b in zip(record["lo"],record["hi"]))
    if domain!=cell or tuple(map(F,record["K"]))!=band:
        raise ValueError("certificate domain does not match the requested cell")
    verts = corners(cell)
    materials = local_comparisons(cell,verts,order_bounds(cell,verts))
    forms = {}
    for row in record["forms"]:
        eps,eta = row["eps"],row["eta"]
        t = Template(eps,eta,row["coef"])
        if t.q!=tuple(map(F,row["Q"])):
            raise ValueError("macro coefficients do not match the tensor contractions")
        for mat in materials:
            n,den = integer_matrix(np.kron(mat[eps],HYDRO)+np.kron(mat[eta],DEV))
            delta = t.den*n-den*t.num
            if not all(psd(delta[np.ix_(g,g)]) for g in blocks(delta)):
                raise ValueError("translation failed on a material vertex")
        form = (eps,eta,t.q)
        if local_floor(form,band)!=F(row["bound_GPa"]):
            raise ValueError("published bound disagrees with the exact Schur complement")
        forms[eta] = form
    return forms


@lru_cache(maxsize=1)
def trees():
    return read_trees(ROOT/"certificates/inner.json")+read_trees(ROOT/"certificates/search/deep1024.json")


def anchor_rectangles(c):
    return anchors(c,trees(),matrix_grid=10**15,root_digits=12)


def check_cell(job):
    cell,band,record = job
    forms = verify_forms(cell,band,record)
    rectangles = boxed_anchors(order_bounds(cell,corners(cell)),anchor_rectangles)
    rows = []
    for sub in slices(band,8):
        small,large = section(rectangles,sub)
        if small is None or large is None:
            raise ArithmeticError("no constructions cover this whole bulk bin")
        lo,hi = local_floor(forms[1],sub),local_floor(forms[-1],sub)
        if lo>small or large>hi:
            raise ArithmeticError("construction and exclusion disagree")
        rows.append((lo,small,large,hi))
    return rows,rectangles


@lru_cache(maxsize=1)
def added_trees():
    return read_trees(ROOT/"certificates/search/deep256.json")+read_trees(ROOT/"certificates/growth_trees.json.gz")


def enlarge_cell(job):
    cell,band,earlier,rows = job
    def extra(c):
        return anchors(c,added_trees(),include_hill=False,matrix_grid=10**15,root_digits=12)
    points = earlier+boxed_anchors(order_bounds(cell,corners(cell)),extra)
    out = []
    for sub,(lo,old_small,old_large,hi) in zip(slices(band,8),rows):
        small,large = section(points,sub)
        if small is None or large is None or not lo<=small<=old_small or not old_large<=large<=hi:
            raise ArithmeticError("the larger witness collection failed to enclose this cell")
        out.append((lo,small,large,hi))
    return out


def refine_controlling_cells(cover,band,rectangles,rows,dispatch):
    # Adding anchors can only decrease each minimum upper end and increase
    # each maximum lower end. Re-evaluate the cells that can still determine
    # either global worst end, retaining valid baseline proofs for the rest.
    done = set()
    while len(done)<len(cover):
        lows = [max(r[1] for r in cell_rows) for cell_rows in rows]
        highs = [min(r[2] for r in cell_rows) for cell_rows in rows]
        remaining = [i for i in range(len(cover)) if i not in done]
        low_cut = max((lows[i] for i in done),default=None)
        high_cut = min((highs[i] for i in done),default=None)
        low = sorted((i for i in remaining if low_cut is None or lows[i]>low_cut),
                     key=lambda i:lows[i],reverse=True)
        high = sorted((i for i in remaining if high_cut is None or highs[i]<high_cut),
                      key=lambda i:highs[i])
        if not low and not high:
            break
        # Fixed ordering keeps the proof and its per-bin widths independent
        # of the number of workers that replay it.
        batch = list(dict.fromkeys(low[:4]+high[:4]))
        tasks = [(cover[i],band,rectangles[i],rows[i]) for i in batch]
        for i,refined in zip(batch,dispatch(enlarge_cell,tasks)):
            rows[i] = refined
            done.add(i)
    return sorted(done)


def witness_ends(box,band,witnesses):
    values = {}
    for name,desc in witnesses.items():
        c,k = constants(desc["stiffness"]),F(desc["bulk"])
        kr,kv = hill_bulks(c)
        if not (all(a<=v<=b for v,(a,b) in zip(c,box)) and kr<=k<=kv and band[0]<=k<=band[1]):
            raise ValueError("extremum witness outside the admissible measurement set")
        if name in ("inf_min","sup_max"):
            small,large = section(anchor_rectangles(c),(k,k))
            values[name] = small if name=="inf_min" else large
        elif name in ("sup_min","inf_max"):
            at = compile_bounds(tuple((v,v) for v in c),ROOT/"certificates/translations_deep.json")
            lo,hi = at((k,k))
            values[name] = lo if name=="sup_min" else hi
        else:
            raise ValueError("unknown extremum witness")
    return values


def verify_point(pack,proof_name="zinc66_deep.json"):
    proof = json.loads((ROOT/"certificates"/proof_name).read_text())
    existing = replay(proof)
    cell,band = tuple((x,x) for x in ZINC),(F(66),F(66))
    form = verify_forms(cell,band,pack["point"])[-1]
    extra = local_floor(form,band)
    old = F(existing["maximum"][1])
    with gzip.open(ROOT/"certificates/quadratic/max.json.gz","rt") as stream:
        datum = json.load(stream)
    if constants(datum["crystal"])!=ZINC or F(datum["K"])!=66:
        raise ValueError("the nominal relaxation witness refers to a different input")
    primal = verify_moments(datum)
    if primal>min(old,extra):
        raise ArithmeticError("nominal upper exclusion conflicts with the relaxation witness")
    return {"minimum":existing["minimum"],
            "maximum":[existing["maximum"][0],decimal(min(old,extra),8,True)],
            "additional_upper_exclusion_exact":str(extra),
            "additional_quadratic_upper_improvement_at_most":decimal(min(old,extra)-primal,8,True)}


def check(pack,jobs,point_only,growth=False):
    if F(pack["scale_GPa"])!=SCALE or tuple(pack["words"])!=WORDS:
        raise ValueError("unexpected normalization or invariant contraction order")
    nominal = verify_point(pack,"zinc66_growth.json" if growth else "zinc66_deep.json")
    if point_only:
        return {"units":"GPa","nominal_K66":nominal}
    box,band = read_problem(json.loads((ROOT/"examples/zinc_box.json").read_text()))
    common = common_bulks(box,corners(box))
    if common is None or not common[0]<=band[0]<=band[1]<=common[1]:
        raise ValueError("the fixed measurement certificate expects a common feasible bulk band")
    cover = list(itertools.product(*stiffness_axes(box,(2,2,2,2,2))))
    if len(cover)!=32 or len(pack["cells"])!=len(cover):
        raise ValueError("expected one proof for every cell of the full bisection")
    global_lower = verify_forms(box,band,pack["whole"])[1]
    tasks = [(c,band,d) for c,d in zip(cover,pack["cells"])]
    extra = {}
    with (ProcessPoolExecutor(max_workers=jobs) if jobs>1 else nullcontext()) as pool:
        dispatch = pool.map if pool is not None else map
        checked = list(dispatch(check_cell,tasks))
        rows = [r for r,_ in checked]
        if growth:
            from replay_growth import band_witness
            rectangles = [p for _,p in checked]
            extra["cells_using_larger_trees"] = refine_controlling_cells(cover,band,rectangles,rows,dispatch)
            witness_jobs = [(side,constants(pack["witnesses"][key]["stiffness"]),band)
                            for side,key in (("minimum","inf_min"),("maximum","sup_max"))]
            extra["additional_witnesses"] = dict(dispatch(band_witness,witness_jobs))
    combined = []
    for sub,all_cells in zip(slices(band,8),zip(*rows)):
        lower = max(local_floor(global_lower,sub),min(r[0] for r in all_cells))
        combined.append((lower,max(r[1] for r in all_cells),min(r[2] for r in all_cells),max(r[3] for r in all_cells)))
    lo,small = min(t[0] for t in combined),max(t[1] for t in combined)
    large,hi = min(t[2] for t in combined),max(t[3] for t in combined)
    w = witness_ends(box,band,pack["witnesses"])
    reported_witnesses = dict(pack["witnesses"])
    if growth:
        attainable = extra["additional_witnesses"]
        for key,side,sign in (("inf_min","minimum",1),("sup_max","maximum",-1)):
            record = attainable[side]
            value = F(record["bound_GPa"])
            if sign*value<sign*w[key]:
                w[key] = value
                reported_witnesses[key] = {"stiffness":record["stiffness"],**record["witness"]}
    def bounds(a,b):
        if a>b:
            raise ArithmeticError("reversed final bracket")
        return [decimal(a,8),decimal(b,8,True)]
    extrema = {"infimum_minimum":bounds(lo,w["inf_min"]),"supremum_minimum":bounds(w["sup_min"],small),
               "infimum_maximum":bounds(large,w["inf_max"]),"supremum_maximum":bounds(w["sup_max"],hi)}
    # Only admissible point data can cap a uniform quadratic exclusion.
    primal = []
    for side in ("min","max"):
        with gzip.open(ROOT/"certificates/quadratic"/("box_"+side+".json.gz"),"rt") as stream:
            d = json.load(stream)
        if not (all(a<=v<=b for v,(a,b) in zip(constants(d["crystal"]),box)) and band[0]<=F(d["K"])<=band[1]):
            raise ValueError("relaxation witness outside the measurement set")
        primal.append(verify_moments(d))
    return {**extra,"units":"GPa","nominal_K66":nominal,"measurement_input":"examples/zinc_box.json",
            "measured_bulk":list(map(str,band)),"bulk_projection_common_to_all":list(map(str,common)),
            "stiffness_cells":len(cover),"closed_bulk_bins":8,
            "uniform":{"minimum":bounds(lo,small),"maximum":bounds(large,hi)},
            "included_in_every_slice":[decimal(small,8,True),decimal(large,8)],
            "worst_width_within_any_bulk_bin":[decimal(max(r[1]-r[0] for r in combined),8,True),
                                               decimal(max(r[3]-r[2] for r in combined),8,True)],
            "over_all_measurements":extrema,"witness_inputs":reported_witnesses,
            "uniform_quadratic_lower_exclusion":bounds(lo,primal[0]),
            "uniform_quadratic_upper_exclusion":bounds(primal[1],hi),
            "additional_uniform_quadratic_improvement_at_most":[decimal(primal[0]-lo,8,True),decimal(hi-primal[1],8,True)]}


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--point-only",action="store_true")
    p.add_argument("--growth",action="store_true",help="include the new 4,096- and 16,384-grain witnesses")
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    if args.jobs<1:
        p.error("jobs must be positive")
    start=time.perf_counter()
    pack=json.loads((ROOT/"certificates/measurement32.json").read_text())
    answer=check(pack,args.jobs,args.point_only,args.growth)
    answer["replay_seconds"]=round(time.perf_counter()-start,3)
    answer["workers"]=args.jobs
    out=json.dumps(answer,indent=2)+"\n"
    if args.output:
        args.output.write_text(out)
    print(out,end="")
