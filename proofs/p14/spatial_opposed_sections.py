"""Certified 3D sections for equal volumes of (c,1) and (1,c), c=2 or 10."""

from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from finite_staircase_sections import angular_join, at_bulk, coated, edge, shear_shift, shifted


ARCHIVE = "spatial_opposed_cells.npz"
EDGES = {
    2: (edge(3,(2,1),(1,2),F(1,2)),edge(3,(1,2),(2,1),F(1,2))),
    10: ((F(104,41), F(1259,494), F("2.9574897")), (F(500,113), F("3.7940925"), F(6155,1583))),
}
# Lower and upper bulk bounds, a shear bound, and the source proposal digest.
# A lower-branch cell supplies an upper bound on its shear, and conversely.
CELLS = {
    "o2lA_cK-0.45": ("1.4151667","1.4153543","1.4042471","ebcf1a40499a39c51fa790143b8ace9940cbcd3ba2796f649ddb220e1998968c"),
    "o2lA_cK-0.65": ("1.4210862","1.4215405","1.4065922","e0d824367a499ddfb3e2f92dd46e1a04bb1b5ae5e2f0ceeb8c21e08f76c3b7c7"),
    "o2lA_cK-0.9": ("1.4268532","1.4273818","1.4096546","28bc23c950019c8f61a84a7c0fb9263cf667e61f62ca2c490da1a54ddf13881f"),
    "o2lA_cK-1.4": ("1.4351161","1.4356600","1.4155627","710ae4ab868fc6f8a70e994db0bedec68b0f8533227a7143571a83c17564e9a5"),
    "o2lA_cK-2.5": ("1.4378740","1.4386269","1.4180930","45ac0be24c3c6cce0b83ad6138ae131bd559eeb5975c09e8b0873fae1d03b327"),
    "o2uB_cK0.65": ("1.4189625","1.4193031","1.4127898","eb53fbde19a38695a008a498d3748d7b5a0140e1ee1382ec074e78756365f0f4"),
    "o2uB_cK0.75": ("1.4163680","1.4168302","1.4116277","6c3d5840078109ebd43d68445b29dc401b3c2266e6b878d901f28c8869c8ad0c"),
    "o2uB_cK1.1": ("1.4144083","1.4150426","1.4103479","104a4399a45de5e4eda97f84212bc1df732f2fd67d8bd84664964cacecd50854"),
    "o2uB_cK1.8": ("1.4133528","1.4141115","1.4094016","73cd60a5637c9583f518440d2233b70d8cb39e2465abc819ed0416c7fc533f8f"),
    "o2uB_cK0.55": ("1.4384273","1.4384655","1.4203579","3204d66228982cac2702966417bb5ce86c4d5d51ac9b3833eae43f4f676fb1c5"),
    "o10lA_cK-0.3": ("2.5423928","2.5479700","2.5502615","6eae7fb2b9313035c2642f68605a3aa3a648c9aa0e77ad3fa2459bc3c91ab03d"),
    "o10lA_cK-0.45": ("2.7640529","2.7984394","2.6147509","290512df764a5eadecaa6ad4a42b9527b6057295f50cafb6788ece5abaedc33d"),
    "o10lA_cK-0.6": ("2.9377012","2.9930275","2.6718690","1541f68b2e75b0ff25239e667f37a1e9954fd76f6de256d07f6237bc312cf585"),
    "o10lA_cK-0.75": ("3.0656747","3.1313385","2.7146128","5a93266d4811b9fa3803697384011a23a81d8f80ea0ceb73cf455702ac4f385b"),
    "o10lA_cK-0.9": ("3.1562335","3.2289631","2.7497671","e4b4701d7f4a49e6c3f57af90f56fd517de40c1588521362a2727e2df20c2caa"),
    "o10lA_cK-1.1": ("3.2226429","3.3011830","2.7835748","1dcd82250b82cf4d398baaf54b7fe626cd5f994e7fe1340ff9ca1eb3c965f75c"),
    "o10uB_cK0.75": ("4.3961316","4.4086520","3.8692248","ef758667de8594adccc329be178f678037c2a387c7465ea2bd9862df9092e36f"),
    "o10uB_cK0.9": ("4.0189854","4.0332468","3.7370693","956ff5c8f30e026a5c18ccaec9385d085c0954667a18b1e285f635fa6fe4e58c"),
    "o10uB_cK1.1": ("3.0267213","3.0432443","3.4327532","1bb6d8f114be5309972c6570f9feb0248f347e59bdb352239f9b8291db04479b"),
    "o10uB_cK1.4": ("2.8120618","2.8317937","3.3476892","73f328f100c2363fc846172e7e7755001f52d3eaadbd1b023f30e0d135f558e1"),
    "o10uB_cK1.8": ("2.7484589","2.7699131","3.2992851","fe11d55288576b026280ac1add03ad172f832b93e65a832ed728125fd4cc2c02"),
}

# Original 32-cube geometry using the same nodal data as the refined row.
DIRECT = {
    "o2lA_cK-0.65": ("1.4250722","1.4263456","1.4090019"),
    "o2lA_cK-0.9": ("1.4307177","1.4321699","1.4127419"),
    "o2lA_cK-1.4": ("1.4365338","1.4379856","1.4174179"),
    "o2uB_cK0.65": ("1.4179691","1.4188581","1.4122175"),
    "o10lA_cK-0.6": ("3.2342689","3.3990247","2.8195933"),
    "o10lA_cK-0.75": ("3.4043889","3.5866430","2.9015950"),
    "o10lA_cK-0.9": ("3.5211731","3.7129899","2.9695000"),
    "o10lA_cK-1.1": ("3.6106165","3.8091081","3.0361846"),
    "o10uB_cK0.9": ("4.0023209","4.0234907","3.7303484"),
    "o10uB_cK1.1": ("2.9780652","3.0099134","3.4033810"),
    "o10uB_cK1.8": ("2.6798072","2.7215843","3.2542598"),
}


def parameters(name):
    contrast = 10 if name.startswith("o10") else 2
    upper = "uB" in name
    matrix = (1,contrast) if upper else (contrast,1)
    return contrast, upper, matrix


def import_geometries():
    import numpy as np
    from verify_spatial_support_cells import quantize
    here = Path(__file__).resolve().parent
    partner = here.parent/"milton-14-clean-fable"/"tools"/"runs_xpu3d"
    records = {}
    for name,row in CELLS.items():
        source = partner/(name+".npz")
        assert sha256(source.read_bytes()).hexdigest()==row[-1]
        _,_,matrix = parameters(name)
        with np.load(source) as data:
            assert tuple(data["matrix"])==matrix and tuple(data["core"])==matrix[::-1]
        for tag,values in zip(("density","atoms","mass"),quantize(source)):
            records[name+"_"+tag] = values
    target = here/ARCHIVE
    temp = target.with_suffix(".new.npz")
    np.savez_compressed(temp,**records)
    temp.replace(target)


def check_cell(name,refined=True):
    from verify_spatial_support_cells import load
    from verify_spatial_support_elasticity import opposed_voxel_energies
    _,upper,matrix = parameters(name)
    lo,hi,shear = opposed_voxel_energies(load(name,ARCHIVE),matrix,matrix[::-1],
                                         lower_shear=upper,refined=refined)
    a,b,v = map(float,(CELLS if refined else DIRECT)[name][:3])
    assert a<lo<=hi<b and (shear>v if upper else shear<v)
    print(name,lo,hi,shear,flush=True)


@lru_cache(maxsize=2)
def knots(contrast):
    left,right = EDGES[contrast]
    nodes = [[(left[0],left[i]),(right[0],right[i])] for i in (1,2)]
    for name,row in (*CELLS.items(),*DIRECT.items()):
        c,upper,_ = parameters(name)
        if c!=contrast:
            continue
        a,b,v = map(F,row[:3])
        k = b if upper else a
        assert left[0]<k<right[0]
        opposite = nodes[not upper][:2]
        other_shear = at_bulk(3,*opposite,k)
        if upper:
            assert other_shear<=v<=right[2]
        else:
            assert left[1]<=v<=other_shear
        nodes[upper].append((k,v))
    # Also join the cell witnesses to interior bulks attained by recoating
    # the extreme-bulk constructions at a different inner phase fraction.
    from planar_translation_vertices import inverse_shift
    from verify_aligned_honeycomb_edge import attained_with_tiles
    from math import ceil, floor
    phase=(F(contrast),F(1))
    for i in range(1,10):
        k=left[0]+(right[0]-left[0])*i/10
        shift=inverse_shift(F(1,2),*phase,k)
        bands=[coated(3,p,p[::-1],F(1,2),shift,statistic=attained_with_tiles,certified_cells=True)
               for p in (phase,phase[::-1])]
        low=F(ceil(10**8*min(a for a,_ in bands)),10**8)
        high=F(floor(10**8*max(b for _,b in bands)),10**8)
        assert low<=high
        nodes[0].append((k,low))
        nodes[1].append((k,high))
    return tuple(tuple(sorted(row)) for row in nodes)


@lru_cache(maxsize=2048)
def section(contrast, bulk):
    k = F(bulk)
    left,right = EDGES[contrast]
    if not left[0]<=k<=right[0]:
        raise ValueError("Bulk lies outside the physical range")
    result = []
    for index,points in enumerate(knots(contrast)):
        values = [s for x,s in points if x==k]
        for a,b in combinations(points,2):
            if a[0]<k<b[0]:
                values.extend((angular_join(3,a,b,k)[index],angular_join(3,b,a,k)[index]))
        result.append((max if index else min)(values))
    return tuple(result)


@lru_cache(maxsize=8)
def translation_directions(contrast,name):
    """Admissible directions for one translation, with exact scaled minor coefficients."""
    from spatial_four_tests import build_test, split_coefficients
    test=build_test(name,(contrast,1),(1,contrast))
    quad=lambda m: tuple(map(F,split_coefficients(m)))
    checks=[(quad(matrix),strict) for matrix,strict in test.admissible]
    forms=list(map(quad,(test.axial_slack,test.first,test.rest)))
    rows=set()
    def add(s,b,c):
        def evaluate(row):
            a,x,y,z=row
            return a*s+x*b*b+y*b*c+z*c*c
        if not all(evaluate(v)>0 if strict else evaluate(v)>=0 for v,strict in checks):
            return
        h,first,rest=map(evaluate,forms)
        assert min(h,first,rest)>=0
        if rest:
            rows.add((6*h/rest,first/rest))
        elif h or first:
            rows.add((None,None))  # The shear diagonal itself must be nonnegative.
    add(F(1),F(0),F(0))
    slopes={F(j,16) for j in range(-128,129)}
    slopes.update(1/t for t in tuple(slopes) if t)
    # Small admissible intervals and stationary directions are easy to miss
    # on a uniform grid. Floating roots propose rationals; add() checks them.
    import numpy as np
    def add_roots(poly):
        for value in np.polynomial.polynomial.polyroots(list(map(float,poly))):
            if abs(value.imag)<1e-8 and abs(value.real)<1e7:
                root=F(round(value.real*10**9),10**9)
                slopes.update((root,root.limit_denominator(10000),root-F(1,10**8),root+F(1,10**8)))
    def wronskian(q,r):
        a,b,c=q
        h,j,k=r
        return b*h-a*j,2*(c*h-a*k),c*j-b*k
    limits=[(v[0],v[1:]) for v,_ in checks if v[0]]+[(F(1),(F(0),)*3)]
    dmax=(F(4*(contrast-1),3) if name in ("U","E") else F(contrast-1,12*contrast))
    for coef,base in limits:
        def restricted(v):
            return tuple(x-v[0]*y/coef for x,y in zip(v[1:],base))
        for v,_ in checks:
            add_roots(restricted(v))
        h,first,rest=map(restricted,forms)
        add_roots(rest)
        for i in range(13):
            d=dmax*i/12
            add_roots(wronskian(tuple(6*d*x+y for x,y in zip(h,first)),rest))
    for b,c in [(F(0),F(1))]+[(F(1),t) for t in slopes]:
        lower,upper=F(0),None
        for (a,x,y,z),_ in checks:
            v=x*b*b+y*b*c+z*c*c
            if a>0:
                lower=max(lower,-v/a)
            elif a<0:
                upper=-v/a if upper is None else min(upper,-v/a)
        if upper is not None and upper<lower:
            continue
        step=(upper-lower if upper is not None else F(1))/10**8
        candidates=[lower,lower+step]
        if upper is not None:
            candidates.extend((upper,upper-step))
        for s in candidates:
            add(s,b,c)
    if (None,None) in rows:
        return test.offset,((None,None),)
    # Only lines which can maximize slope*d+intercept for d>=0 are needed.
    frontier=[]
    for slope,intercept in sorted(rows,reverse=True):
        if not frontier or intercept>frontier[-1][1]:
            frontier.append((slope,intercept))
    assert frontier
    return test.offset,tuple(frontier)


@lru_cache(maxsize=8192)
def translation_endpoint(contrast,name,bulk):
    from planar_translation_vertices import inverse_shift
    offset,rows=translation_directions(contrast,name)
    x=inverse_shift(F(1,2),F(contrast),F(1),bulk)
    d=F(offset[0,0])+(x if name in ("U","E") else 1/(9*x))
    assert d>=0
    lower=name in ("L","E")
    limit=shear_shift(3,F(1),F(1)) if lower else shear_shift(3,F(contrast),F(contrast))
    if rows==((None,None),) or (not d and any(intercept for _,intercept in rows)):
        e=0
    else:
        if d:
            denom=max(slope*d+intercept for slope,intercept in rows)
            if not denom:
                return shifted(F(1,2),F(1),F(contrast),limit)
            e=-d/denom
        else:
            slope=max(a for a,_ in rows)
            if not slope:
                return shifted(F(1,2),F(1),F(contrast),limit)
            e=-1/slope
    shear=e-F(offset[1,1])
    if shear>0:
        limit=max(limit,5*shear/2) if lower else min(limit,1/(10*shear))
    return shifted(F(1,2),F(1),F(contrast),limit)


def outer_box(contrast,left,right):
    """Bound the four-test interval simultaneously at every bulk in [left,right]."""
    ends={name:translation_endpoint(contrast,name,right if name in ("U","E") else left)
          for name in ("E","L","U","S")}
    return max(ends["E"],ends["L"]),min(ends["U"],ends["S"])


def coverage(contrast,share,start=None,stop=None):
    left,right=EDGES[contrast]
    start=left[0] if start is None else start
    stop=right[0] if stop is None else stop
    points=sorted({start,stop}|{x for row in knots(contrast) for x,_ in row if start<x<stop})
    stack=list(zip(points,points[1:]))
    count=0
    while stack:
        a,b=stack.pop()
        l1,h1=section(contrast,a)
        l2,h2=section(contrast,b)
        o1,o2=outer_box(contrast,a,b)
        if min(h1,h2)-max(l1,l2)>share*(o2-o1):
            count+=1
            continue
        assert b-a>(stop-start)/2**22,(contrast,share,float(a),float(b))
        middle=(a+b)/2
        stack.extend(((a,middle),(middle,b)))
    return count


def check_sections():
    from finite_staircase_sections import attainable_interval, edge
    from spatial_four_tests import exact_four_test_fiber
    from verify_aligned_honeycomb_edge import attained_with_tiles
    samples={
        2: (("1/4","1.40569633","1.41268043","1.40409584","1.41453750"),
            ("1/2","1.40913933","1.41552491","1.40590740","1.41679769"),
            ("3/4","1.41340963","1.41833153","1.40935313","1.41896764")),
        10: (("1/10","2.60329141","3.25781781","2.54288709","3.56165737"),
             ("1/4","2.69567995","3.42836982","2.53892115","3.65794338"),
             ("1/2","2.91159154","3.63335300","2.54755515","3.76601788")),
    }
    for c,rows in samples.items():
        phase=(F(c),F(1))
        left,right=EDGES[c]
        for i,p in enumerate((phase,phase[::-1])):
            k,a,b=edge(3,p,p[::-1],F(1,2),statistic=attained_with_tiles,certified_cells=True)
            fixed=EDGES[c][i]
            assert k==fixed[0] and a<=fixed[1]<=fixed[2]<=b
        for row in rows:
            t,lo,hi,ol,oh=map(F,row)
            k=left[0]+t*(right[0]-left[0])
            a,b=attainable_interval(3,phase,phase[::-1],F(1,2),k,certified_cells=True)
            h,j=exact_four_test_fiber(phase,phase[::-1],F(1,2),k)
            bound=outer_box(c,k,k)
            assert bound[0]<=h and j<=bound[1]
            assert ol<=h<=a<=lo<hi<=b<=j<=oh
            print("Prescribed bulk",k,"attained",lo,hi,"four-test outer",ol,oh,flush=True)
        targets=((".507","0","1"),(".5863","0",".5"),(".6578","0",".3")) if c==2 else (
                  (".249","0","1"),(".59",".1",".5"),(".639",".15",".3"))
        for value,start,stop in targets:
            a=left[0]+F(start)*(right[0]-left[0])
            b=left[0]+F(stop)*(right[0]-left[0])
            print("Coverage",c,value,coverage(c,F(value),a,b),flush=True)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--import-cells",action="store_true")
    parser.add_argument("--cell",choices=sorted(CELLS))
    parser.add_argument("--direct-cell",choices=sorted(DIRECT))
    args=parser.parse_args()
    if args.import_cells:
        import_geometries()
    if args.cell:
        check_cell(args.cell)
    if args.direct_cell:
        check_cell(args.direct_cell,False)
    if not any((args.cell,args.direct_cell,args.import_cells)):
        check_sections()
