"""Compile the finite support directions for a requested physical shear error."""

import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from axial_shear import root_interval
from energy_bounds import (METRIC, RAW, bounded_laminate, cartesian_lower, certificate, crystal_matrices,
                           inverse, macro_matrix, rational_lift, region_shape)


# Physical upper bound from the six-load trial majorant and its coarse root (P14).
BENCHMARK_MINIMUM_UPPER = F(320817716424, 10**12)


def ceil_log2(x):
    """Smallest integer n with x <= 2**n, using rational comparisons."""
    if x <= 0:
        raise ValueError("a positive quantity is required")
    a, b = x.numerator, x.denominator
    n = a.bit_length()-b.bit_length()
    return n+int(a > b << n if n >= 0 else a << -n > b)


def schedule(xspan, yspan, value_error, log_cap):
    if xspan == 0 or yspan <= value_error:
        return {"count": 1, "weights": ["0"]}
    first = -ceil_log2(xspan/value_error)
    cap = max(first, log_cap)
    subdivisions = math.ceil(yspan/value_error)
    return {"count": (cap-first)*subdivisions+2, "first_binary_exponent": first,
            "last_binary_exponent": cap, "subdivisions_per_octave": subdivisions}


def weight_at(grid, i):
    if type(i) is not int or not 0 <= i < grid["count"]:
        raise ValueError("weight_index is outside the selected grid")
    if i == 0:
        return {"factor": "0", "binary_exponent": 0}
    j, k = divmod(i-1, grid["subdivisions_per_octave"])
    return {"factor": str(1+F(k, grid["subdivisions_per_octave"])),
            "binary_exponent": grid["first_binary_exponent"]+j}


def terminal_interval(raw, normal, *, hydro=False):
    lift = rational_lift(normal)
    green = lift@inverse(lift.T@raw@lift)@lift.T
    metric = np.diag(METRIC).astype(object)
    trace = np.array([1,1,1,0,0,0])
    load = F(1,3)*np.outer(trace,trace)
    if not hydro:
        load = np.diag([F(1,int(i)) for i in METRIC])-load
    z = np.sum(load*(raw-raw@green@raw))
    linear = 2*np.sum(load*(metric@green@raw))-(1 if hydro else 5)
    q = np.sum(load*(metric@green@metric))
    return root_interval(z,linear,q)


def constructed_sides(c, s, lam, start, normals):
    """Five explicit hydrostatically uniform layers followed by the positive root (F)."""
    trace = np.array([1,1,1,0,0,0])
    unit = np.eye(3,dtype=int)
    result = []
    for name, material in (("reuss",s),("voigt",c)):
        response = material@trace
        # Use sqrt(2) times the off-diagonal entries. During the two coordinate
        # half turns this only rescales the cross-product normal; afterward G is diagonal.
        g = np.diag(response[:3]).astype(object)
        for i,(k,j) in enumerate(((1,2),(2,0),(0,1))):
            g[k,j] = g[j,k] = response[3+i]
        bounds = start.copy()
        for axis, frac in ((unit[0],F(1,2)),(unit[1],F(1,2)),(unit[0]+unit[1],F(1,2)),
                           (unit[0]+unit[2],F(2,3)),(unit[0]+unit[1],F(1,2))):
            rot = 2*np.outer(axis,axis)//int(axis@axis)-unit
            n = axis
            if name == "voigt":
                cross = np.cross(axis.astype(object),g@axis)
                if np.any(cross):
                    n = cross
            g = (1-frac)*g+frac*rot@g@rot.T
            rotated_basis = rot.T @ RAW @ rot
            pullback = rotated_basis[:,[0,1,2,1,2,0],[0,1,2,2,0,1]].T
            lift = rational_lift(n)
            bounds = [bounded_laminate(raw,pullback.T@raw@pullback,frac,lift,sign)
                      for raw,sign in zip(bounds,(-1,1))]
        if np.any(g != (np.trace(g)/3)*unit):
            raise ArithmeticError("the terminal hydrostatic response is not spherical")
        boxes = [(lam*terminal_interval(bounds[0],n)[0]/2,lam*terminal_interval(bounds[1],n)[1]/2)
                 for n in normals]
        unit_error = lam/10**12
        result.append((unit_error*math.ceil(min(b for _,b in boxes)/unit_error),
                       unit_error*math.floor(max(a for a,_ in boxes)/unit_error),
                       unit_error*math.floor(min(a for a,_ in boxes)/unit_error)))
    return result


def one_sided_upper(points, target):
    allowed = [y for x,y in points if x <= target]
    for left, first in points:
        if left >= target:
            continue
        for right, last in points:
            if right > target:
                allowed.append(first+(target-left)*(last-first)/(right-left))
    return min(allowed)


def translated_floors(c, s, a, loads, provided=None):
    floors = {1:F(0), -1:F(0)}
    verified = {}
    for eps, side in ((1,"reuss"),(-1,"voigt")):
        hydro = (c,s,[2,3,4]) if eps==1 else (s,c,[0,1,5])
        for eta, name in ((1,"minimum"),(-1,"maximum")):
            shear = (c,s,[2,3,4]) if eta==1 else (s,c,[0,1,5])
            accepted = []
            key = side+"_"+name
            requests = []
            for r in loads:
                if r < 0:
                    raise ValueError("translation_loads must contain nonnegative weights")
                fit = [1.,math.sqrt(float(1/(5*r)))] if r>=1 else [math.sqrt(float(5*r)),1.]
                requests.append((np.asarray(fit),None))
            for coeffs in (provided or {}).get(key,[]):
                if len(coeffs) != 12:
                    raise ValueError("a prescribed translation needs twelve rational coefficients")
                requests.append((None,np.array(list(map(F,coeffs)),dtype=object)))
            for fit,coeffs in requests:
                row = certificate(hydro[0],hydro[1],fit,hydro[2],shear=None if eps==eta else shear,
                                  prescribed=coeffs)
                q00,q01 = map(F,row["macro_matrix"][0])
                q11 = F(row["macro_matrix"][1][1])
                diff = a**eps-q00
                if diff<0 or diff==0 and q01:
                    raise ArithmeticError("inconsistent hydrostatic translation at an admissible bulk")
                lower = (q11+(q01*q01/diff if diff else 0))/5
                floors[eta] = max(floors[eta],lower)
                accepted.append(row["coefficients"])
            verified[key] = accepted
    if provided and provided.keys()-verified.keys():
        raise ValueError("unknown sign name in translations")
    return floors,verified


def bounds_from_samples(samples, target, near, far, ymin, ymax, side_estimate, grid):
    """Bound sup_r H(r)-r*target using certified input intervals at arbitrary weights."""
    rows = {F(0):(ymin,ymax)}
    for r,low,high in samples:
        r,low,high = map(F,(r,low,high))
        if r < 0 or low > high:
            raise ValueError("support samples require a nonnegative weight and ordered endpoints")
        oldlo,oldhi = rows.get(r,(r*near+ymin,r*near+side_estimate))
        rows[r] = max(oldlo,low,r*near+ymin), min(oldhi,high,r*near+side_estimate)
        if rows[r][0] > rows[r][1]:
            raise ValueError("support samples conflict with known bounds")
    lower = max(low-r*target for r,(low,_) in rows.items())
    neg, pos = near-target, far-target
    weights = sorted(rows)
    last = weights[-1]
    upper = side_estimate+last*neg
    if last and (near==far or ("last_binary_exponent" in grid and
                               -ceil_log2(1/last) >= grid["last_binary_exponent"])):
        upper = min(upper,rows[last][1]-last*target+F(grid["required_support_interval_width"]))
    for l,r in zip(weights,weights[1:]):
        left, right = rows[l][1]-l*target, rows[r][1]-r*target
        step = r-l
        if far!=near:
            step = min(step,max(0,(right-left+(l-r)*neg)/(far-near)))
        upper = max(upper,min(left+step*pos,right+(l+step-r)*neg))
    return max(ymin,lower),min(ymax,upper)


def supplied_support_section(problem, result, grids, ar, av, br, bv):
    """The returned intervals are conditional on the supplied support certificates."""
    import sympy as sp
    samples = problem["support_enclosures"]
    if not isinstance(samples,dict) or samples.keys()-grids.keys():
        raise ValueError("support_enclosures must use the sign names in support_grids")
    a = 3*F(problem["bulk"])
    ends = {}
    for eta,name in ((1,"minimum"),(-1,"maximum")):
        limits = []
        for eps,side in ((1,"reuss"),(-1,"voigt")):
            key = side+"_"+name
            near,far = sorted((ar**eps,av**eps))
            ymin,ymax = sorted((br**eta,bv**eta))
            yside = (2*F(result["side_inward_estimates"][side][int(eta<0)]))**eta
            limits.append(bounds_from_samples(samples.get(key,[]),a**eps,near,far,ymin,ymax,yside,grids[key]))
        lo,hi = map(max,zip(*limits))
        candidate = (lo/2,hi/2) if eta>0 else (1/(2*hi),1/(2*lo))
        old = list(map(sp.sympify,result[name+"_shear_enclosure"]))
        endpoints = max(old[0],sp.Rational(candidate[0])), min(old[1],sp.Rational(candidate[1]))
        if endpoints[0]>endpoints[1]:
            raise ValueError("support samples are inconsistent with the attainable section")
        ends[name+"_shear_enclosure"] = endpoints
    met = max(hi-lo for lo,hi in ends.values()) <= sp.Rational(F(problem["tolerance"]))
    return {**{key:list(map(str,value)) for key,value in ends.items()},"requested_tolerance_met":bool(met)}


def cubic_constants(c, hydro):
    """Recover the cubic axes' two shear eigenvalues in any supplied Kelvin frame."""
    import sympy as sp
    from hill_shear_slices import spatial
    trace = np.array([1,1,1,0,0,0])
    j = F(1,3)*np.outer(trace,trace)
    d = np.eye(6,dtype=int)-j
    mean = (np.trace(c)-hydro)/5
    t = c-hydro*j-mean*d
    squared = t@t
    if np.trace(squared)==0:
        return None
    offset = np.trace(squared@t)/np.trace(squared)
    if offset==0 or np.any((t-3*offset*d)@(t+2*offset*d)):
        return None
    # The multiplicity-two eigenspace must be simultaneously diagonalizable.
    columns = [spatial(sp.Matrix(col)) for col in (t+2*offset*d).T if np.any(col)]
    if any(not (a*b-b*a).applyfunc(sp.expand).is_zero_matrix for i,a in enumerate(columns) for b in columns[:i]):
        return None
    return mean+3*offset,mean-2*offset


def physical_section(problem, c, s, lam, upper, ar, av, br, bv):
    """Unconditional endpoint brackets at a rational bulk, including both Hill bulks."""
    import sympy as sp
    from opposite_corners import evaluate as opposite
    from hill_endpoint_witness import check_witness
    from moment_gap import cubic_lower_bound
    a = 3*F(problem["bulk"])
    bounds = opposite({"stiffness":c,"bulk":str(a/3)})
    outer = bounds.get("at_bulk",{}).get("all_physical_shears_between",bounds["hill_shear_interval"])
    normals = [tuple(map(F,n)) for n in problem.get("material_normals",
               [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]])]
    if not normals or any(len(n)!=3 or not any(n) for n in normals):
        raise ValueError("expected nonzero three-component material_normals")
    start = [cartesian_lower(c/lam,lam/upper), -cartesian_lower(-c/lam,lam/upper)]
    sides = [row[:2] for row in constructed_sides(c,s,lam,start,normals)]
    for i,name in enumerate(("reuss","voigt")):
        for data in problem.get(name+"_witnesses",[]):
            row = check_witness(sp.Matrix(c.tolist()),sp.Matrix(s.tolist()),i==0,data)
            # Input witnesses may involve sqrt(2). Round their positive energy
            # upper estimates outwards so subsequent interpolation stays rational.
            qc,qs = [step*int(sp.ceiling(sp.sympify(row[key])/step)) for key, step in
                     (("strain_energy_upper_bound",lam/10**12),("stress_energy_upper_bound",1/(upper*10**12)))]
            sides[i] = min(sides[i][0],qc/2),max(sides[i][1],1/(2*qs))
    upper_y = []
    boxes = []
    for n in normals:
        ah = [lam*terminal_interval(raw,n,hydro=True)[i] for i,raw in enumerate(start)]
        bh = [lam*terminal_interval(raw,n)[i] for i,raw in enumerate(start)]
        boxes.append(((max(ar,ah[0]),min(av,ah[1])),(max(br,bh[0]),min(bv,bh[1]))))
    for eta in (1,-1):
        yr,yv = [(2*b[0]) if eta == 1 else 1/(2*b[1]) for b in sides]
        bounds_at_bulk = []
        for eps in (1,-1):
            points = [(ar**eps,yr),(av**eps,yv)]
            points.extend((max(x**eps for x in ah),max(y**eta for y in bh)) for ah,bh in boxes)
            bounds_at_bulk.append(one_sided_upper(points,a**eps))
        upper_y.append(max(bounds_at_bulk))
    unit_error = lam/10**12
    low_inner = min(unit_error*math.ceil(upper_y[0]/(2*unit_error)),bv/2)
    high_inner = max(unit_error*math.floor(1/(2*upper_y[1]*unit_error)),br/2)
    lower_outer,upper_outer = map(sp.sympify,outer)
    lower_outer = max(lower_outer,cubic_lower_bound(sp.Matrix(s.tolist()),sp.Rational(a)))
    extra = {}
    cubic = cubic_constants(c,av) if ar==av else None
    if cubic is not None:
        diagonal,off_diagonal = cubic
        factors = (av,diagonal,2*off_diagonal)
        comparison = F(1923177738529,6000000000000)*min(factors)
        lower_outer = max(lower_outer,sp.Rational(comparison))
        low_inner = min(low_inner,BENCHMARK_MINIMUM_UPPER*max(factors))
        # Directed fluctuation energies of the optimized 128-by-128 trial, (P3).
        fluctuation = (38035200*av + 180740397*diagonal + 145689026*off_diagonal)/10**9
        coupling = (diagonal-off_diagonal)*F(583240103,10**9)
        low_inner = min(low_inner,bv/2 - coupling**2/(10*fluctuation))
        upper_outer = high_inner = bv/2
        extra["cubic_reference_order_factors"] = list(map(str,(min(factors),max(factors))))
    if problem.get("translation_loads") or problem.get("translations"):
        floors,verified = translated_floors(c,s,a,list(map(F,problem.get("translation_loads",[]))),
                                           problem.get("translations"))
        lower_outer = max(lower_outer,sp.Rational(floors[1])/2)
        if floors[-1] > 0:
            upper_outer = min(upper_outer,1/(2*sp.Rational(floors[-1])))
        extra["verified_translations"] = verified
    error = max(sp.Rational(low_inner)-lower_outer,upper_outer-sp.Rational(high_inner))
    return {"bulk":str(a/3),"minimum_shear_enclosure":[str(lower_outer),str(low_inner)],
            "maximum_shear_enclosure":[str(high_inner),str(upper_outer)],
            "requested_tolerance_met":bool(error <= sp.Rational(F(problem["tolerance"]))),
            "included_shear_interval":list(map(str,(low_inner,high_inner))) if low_inner<=high_inner else [],
            "side_inward_estimates":{k:list(map(str,v)) for k,v in zip(("reuss","voigt"),sides)}, **extra}


def evaluate(problem):
    c, s = crystal_matrices(problem)
    delta = F(problem["tolerance"])
    if delta <= 0:
        raise ValueError("physical shear tolerance must be positive")
    shape = region_shape(c,s)
    if "bulk" in problem:
        lo,hi = map(F,shape["bulk_interval"])
        if not lo <= F(problem["bulk"]) <= hi:
            raise ValueError("the prescribed bulk is outside the Hill interval")
    if "shear_interval" in shape:
        return {"shape": shape["shape"], "exact_bulk_interval": shape["bulk_interval"],
                "exact_shear_interval_at_every_bulk": shape["shear_interval"]}
    trace = np.array([1,1,1,0,0,0])
    lam = 1/max(sum(abs(x) for x in row) for row in s)
    upper = max(sum(abs(x) for x in row) for row in c)
    cond = upper/lam
    meyers = math.ceil(32*(cond+1))
    repair_energy = upper*cond*(cond+1)**2/2
    av, ar = trace@c@trace/3, 3/(trace@s@trace)
    bv, br = (np.trace(c)-av)/5, 5/(np.trace(s)-1/ar)
    out = {"physical_shear_tolerance": str(delta), "hill_bulk_interval": [str(ar/3),str(av/3)],
           "hill_shear_interval": [str(br/2),str(bv/2)], "support_grids": {}}
    for side, eps, local, hill_alpha, hydro_conversion, local_upper in (
            ("reuss",1,s,1/ar,1/ar**2,1/lam), ("voigt",-1,c,av,av**2,upper)):
        marker = local@trace-hill_alpha*trace
        marker_squared = marker@marker/3
        xspan = abs(av**eps-ar**eps)
        for shear, eta in (("minimum",1),("maximum",-1)):
            yspan = abs(bv**eta-br**eta)
            value_error = 2*delta/3 if eta == 1 else 2*delta/(3*upper**2)
            physical_repair = value_error/2 if eta == 1 else value_error*lam**2/2
            cap = None
            if marker_squared and yspan>value_error:
                # A0=2**100000. Compute the needed t and r as binary exponents.
                bound = max(100004,100000+ceil_log2(80*repair_energy/physical_repair),
                            (100000+2*meyers*max(0,ceil_log2(2*repair_energy/physical_repair))+7)//8)
                cap = 72*bound+ceil_log2(hydro_conversion*yspan*3*local_upper/marker_squared)
            grid = schedule(xspan,yspan,value_error,cap)
            grid["required_support_interval_width"] = str(value_error)
            out["support_grids"][side+"_"+shear] = grid
    if "weight_index" in problem:
        name = problem["which_grid"]
        if name not in out["support_grids"]:
            raise ValueError("which_grid must name an entry in support_grids")
        out["selected_weight"] = weight_at(out["support_grids"][name],problem["weight_index"])
    if "bulk" in problem:
        section = physical_section(problem,c,s,lam,upper,ar,av,br,bv)
        out["unconditional_section"] = section
        if "support_enclosures" in problem:
            out["conditional_section_from_supplied_support_bounds"] = supplied_support_section(
                problem,section,out["support_grids"],ar,av,br,bv)
    return out


def separation_constants():
    """Uniform bounds from (57) for the collapsing family with 0 < s <= 1/10000."""
    s, t = F(1,10000), F(1,50)
    lo, hi = F(24,25), F(1041,1000)
    y1 = F(6,5)*((3*s+t)**2/9+7*t*t/6)
    y2 = F(6,5)*((3*s-2*t)**2/9+t*t)
    low = (1-y2/hi)/2
    high = (1-y1/lo)/2
    pair = F(499674,10**6)
    assert high-low>F(1,90000) and min(pair-low,high-pair)>F(5,10**6)
    d, strip = 1+2*t, F(1,100)
    ymin = F(6,5)*(4*t*t/9+t*t/3)
    ymax = F(6,5)*(4*t*t/9+t*t)
    voigt_band = (1-(y2-(y2-ymin)*3*hi*strip/(2*d))/hi)/2
    reuss_band = (1-(y1+(ymax-y1)*3*d*strip/lo)/lo)/2
    rescaled_voigt = voigt_band/(1-18*s*s*strip/d)
    assert min(pair-rescaled_voigt, reuss_band-pair)>F(3,10**6)
    return {"fixed_bulk":"1/3","threshold_shear":str(pair),"small_upper_bound":str(low),
            "large_lower_bound":str(high),"gap":str(high-low), "outer_bulk_fraction": str(strip),
            "upper_shear_near_voigt":str(voigt_band),"lower_shear_near_reuss":str(reuss_band)}


def collapsing_rectangle():
    """Two rational secant samples bound the fixed layer constructions for all 0 < s <= 1/10000."""
    from axial_rigidity import axial_material
    t, s0 = F(1,50), F(1,10000)
    d0 = 1+2*t
    normals = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
    lam, upper = F(24,25), F(1041,1000)
    samples = []
    for s in (-s0,-s0/2):
        mat = axial_material([1,3*s,d0,1+t,1-2*t])
        c, compliance = crystal_matrices({"stiffness":mat.tolist()})
        start = [cartesian_lower(c/lam,lam/upper),-cartesian_lower(-c/lam,lam/upper)]
        samples.append(constructed_sides(c,compliance,lam,start,normals))
    slopes = [(b[0]-a[2])/(s0/2) for a,b in zip(*samples)]
    reuss,voigt = [max(b[0]+v*s0/2,b[0]+v*3*s0/2) for b,v in zip(samples[1],slopes)]
    inner_low = F(499673,10**6)
    assert max(voigt, (voigt+reuss)/2) < inner_low
    voigt_floor = (1-F(6,5)*(4*t*t/9+t*t)/lam)/2
    axial_floor = F(4998,10000)
    b = 2*axial_floor
    assert 5*(1-b)-2*(3*s0+d0-b)**2/(1+2*d0)-2*(1+t-b)**2/(1+t) > 0
    span = 18*s0*s0/d0
    min_x, max_x = 2*d0/(1+2*d0), 2*d0/(1+2*d0-span)
    assert F(67,100) < min_x <= max_x < F(68,100) and 1-span > F(99,100)
    weight = F(9,25)
    assert F(1,4)*(1-span)/max_x > weight and voigt_floor < axial_floor
    inner_high = F(499695,10**6)
    assert 1/((1-weight)/voigt_floor+weight/axial_floor) > inner_high
    return {"maximum_coupling_parameter":str(s0),"fraction_from_voigt":["1/4","1/2"],
            "attained_physical_shear_interval":list(map(str,(inner_low,inner_high))),
            "uniform_side_construction_upper_bounds":{"reuss":str(reuss),"voigt":str(voigt)}}


def check_examples():
    c = np.diag([1,1,2,F(1,2),1,2]).tolist()
    plan = evaluate({"stiffness":c,"tolerance":"1/1000"})
    for row in plan["support_grids"].values():
        assert weight_at(row,0)["factor"] == "0"
        last = weight_at(row,row["count"]-1)
        assert last == {"factor":"1","binary_exponent":row["last_binary_exponent"]}
        assert row["count"] > 100 and row["first_binary_exponent"] < row["last_binary_exponent"]
    for b in [F(1,100),F(13,7),F(117,4),F(1,32)]:
        n = ceil_log2(b)
        assert F(2)**(n-1) < b <= F(2)**n
    # Two affine pieces, with a known optimum at r=2/3 for target X=2.
    bounds = bounds_from_samples([(0,1,1),(F(2,3),F(11,3),F(11,3)),(1,4,4)],
                                 F(2),F(1),F(4),F(1),F(3),F(3),{})
    assert bounds == (F(7,3),F(7,3))
    fixed = evaluate({"stiffness":np.diag([1,1,1,F(1,2),F(1,2),F(1,2)]).tolist(),"tolerance":"1/100"})
    assert all(row["count"]==1 for row in fixed["support_grids"].values())
    cases = {}
    for bulk,lo,hi in (("2/5","0.541","0.544"),("5/12","0.5352","0.538"),("4/9","0.5257","0.5279")):
        section=evaluate({"stiffness":c,"bulk":bulk,"tolerance":"1/1000"})["unconditional_section"]
        left,right=map(F,section["included_shear_interval"])
        assert left <= F(lo) < F(hi) <= right and not section["requested_tolerance_met"]
        cases[bulk]=section["included_shear_interval"]
    for n in (2,5,32,2**16):
        eta = F(12,n*n-1)
        hydro = F(6,n-1)
        deficit = 3+eta-hydro
        assert 1+12/eta==n*n and deficit**2-(6+eta)*deficit+9==0
    reference = np.diag([1,1,1,F(1,2),F(1,2),F(1,2)]).tolist()
    ref = evaluate({"stiffness":reference,"bulk":"1/3","tolerance":"1/3200"})["unconditional_section"]
    assert ref["requested_tolerance_met"] and ref["maximum_shear_enclosure"]==["7/20","7/20"]
    assert F(ref["minimum_shear_enclosure"][1]) <= BENCHMARK_MINIMUM_UPPER
    rotated = np.array(reference,dtype=object)
    rotated[0,0]=rotated[1,1]=F(3,4)
    rotated[0,1]=rotated[1,0]=F(1,4)
    rotated[5,5]=F(1)
    assert cubic_constants(rotated,F(1))==(F(1),F(1,2))
    tr = np.array([1,1,1,0,0,0])
    reversed_cubic = F(1,6)*np.outer(tr,tr)+np.diag([F(1,2)]*3+[1]*3)
    other = evaluate({"stiffness":reversed_cubic,"bulk":"1/3","tolerance":"1/50"})["unconditional_section"]
    assert F(other["minimum_shear_enclosure"][1]) <= F(368973374,10**9)
    assert other["maximum_shear_enclosure"] == ["2/5","2/5"]
    impostor = F(1,6)*np.outer(tr,tr)+np.diag([F(1,2)]*3+[1,1,F(1,2)])
    assert cubic_constants(impostor,F(1)) is None
    return {"collapsing_family":separation_constants(),"collapsing_rectangle":collapsing_rectangle(),
            "example_grids":plan["support_grids"],
            "attained_intervals":cases}


def check_coupled():
    """Check the rational supporting translations at the benchmark bulks."""
    z,h = np.array([1,1,1,0,0,0]),np.array([1,-1,0,0,0,0])
    material = np.eye(6,dtype=int)+F(1,3)*(np.outer(z,h)+np.outer(h,z))
    c,s = crystal_matrices({"stiffness":material})
    saved = json.loads((Path(__file__).parent/"certs"/"coupled_supports.json").read_text())
    out = {}
    for k,rows in saved.items():
        provided = {}
        for name,eta in (("minimum",1),("maximum",-1)):
            row = rows[name]
            if row["eta"]!=eta or row["eps"] not in (-1,1):
                raise ArithmeticError("incorrect sign label in coupled crystal certificate")
            side = "reuss" if row["eps"]==1 else "voigt"
            provided[side+"_"+name] = [row["coefficients"]]
        floors,_ = translated_floors(c,s,3*F(k),[],provided)
        out[k] = [str(floors[1]/2),str(1/(2*floors[-1]))]
    return out


def bounds_between_witnesses(bulks, inner, quadratics, lo, hi):
    """Bracket both true shear endpoints throughout [lo, hi] using the two attained sections."""
    k0, k1 = bulks
    if not k0 <= lo <= hi <= k1:
        raise ValueError("the query must lie between the witness bulks")
    floors = {1:F(0), -1:F(0)}
    for eps, eta, q00, q01, q11 in quadratics:
        diff = max((3*lo)**eps,(3*hi)**eps)-q00
        if diff < 0 or (diff == 0 and q01):
            raise ArithmeticError("translation inconsistent with the witness bulk interval")
        floor = (q11+(q01*q01/diff if diff else 0))/5
        floors[eta] = max(floors[eta],floor)
    if floors[-1] <= 0:
        raise ValueError("a positive complementary energy bound is required")
    out = []
    for j, eta in enumerate((1,-1)):
        y0, y1 = [(2*point[j])**eta for point in inner]
        upper = min(y0, y1) if k0 == k1 else max(
            y0+(y1-y0)*(x**eps-k0**eps)/(k1**eps-k0**eps)
            for x in (lo,hi) for eps in (1,-1))
        out.append((floors[eta]/2,upper/2) if eta==1 else (1/(2*upper),1/(2*floors[eta])))
    return out


def coupled_section(query=None):
    """Enclose a prescribed slice, or certify the worst width on the complete benchmark interval."""
    check_coupled()
    data = json.loads((Path(__file__).parent/"certs"/"coupled_supports.json").read_text())
    bulks = sorted(map(F,data))
    inner = [(4593833,4815270),(4536245,4836892),(4501274,4846006),(4480562,4851875),
             (4521271,4845239),(4573873,4828293),(4589027,4781058)]
    # The two integer endpoints divided by 10^7 are attained at each listed bulk.
    # They are checked separately by verify_inner_example.py and verify_endpoint_example.py.
    assert bulks==list(map(F,("1/9","2/15","1/6","2/9","5/18","14/45","1/3")))
    quadratics = []
    for rows in data.values():
        for row in rows.values():
            q = macro_matrix(np.array(list(map(F,row["coefficients"])),dtype=object))
            quadratics.append((row["eps"],row["eta"],q[0,0],q[0,1],q[1,1]))

    inner = [tuple(F(v,10**7) for v in pair) for pair in inner]

    def bounds(i,lo,hi):
        return bounds_between_witnesses(bulks[i:i+2],inner[i:i+2],quadratics,lo,hi)

    if query is not None:
        k = F(query)
        if not bulks[0] <= k <= bulks[-1]:
            raise ValueError("bulk is outside the benchmark Hill interval")
        i = next(i for i in range(len(bulks)-1) if k<=bulks[i+1])
        low,high = bounds(i,k,k)
        return {"bulk":str(k),"minimum_shear_enclosure":list(map(str,low)),
                "maximum_shear_enclosure":list(map(str,high))}
    worst = [F(0),F(0)]
    for i,(k0,k1) in enumerate(zip(bulks,bulks[1:])):
        for part in range(64):
            lo,hi = [k0+(k1-k0)*j/64 for j in (part,part+1)]
            for j,(lower,upper) in enumerate(bounds(i,lo,hi)):
                worst[j] = max(worst[j],upper-lower)
    assert worst[0] < F(1178,100000) and worst[1]<F(4752,10**6)
    return {"bulk_interval":["1/9","1/3"],"certified_bulk_subintervals":384,
            "maximum_enclosure_width_for_minimum_shear":str(worst[0]),
            "maximum_enclosure_width_for_maximum_shear":str(worst[1])}


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            result = check_examples()
        elif sys.argv[1:] == ["--check-coupled"]:
            result = check_coupled()
        elif sys.argv[1:2] == ["--coupled-section"] and len(sys.argv)<=3:
            result = coupled_section(sys.argv[2] if len(sys.argv)==3 else None)
        else:
            result = evaluate(json.load(sys.stdin,parse_float=F))
        print(json.dumps(result,indent=2))
    except (ArithmeticError,KeyError,ValueError,TypeError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
