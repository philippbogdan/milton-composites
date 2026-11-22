"""Certified 3D bulk sections at equal volumes of (1,1) and (10,10)."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from finite_staircase_sections import angular_join, at_bulk, shifted


LEFT = (F(104,41), F(547,232), F("2.43994"))
RIGHT = (F(500,113), F("3.91327"), F(1115,269))

# Label, stiff core, refined voxels, Fourier grid, bulk enclosure, one-sided shear.
CELLS = (
    ("first", True, True, 32, "2.55825", "2.56765", "2.50374"),
    ("first", False, True, 32, "4.35758", "4.37611", "3.78750"),
    ("middle", True, True, 32, "2.66498", "2.67882", "2.59082"),
    ("middle", False, True, 32, "4.22417", "4.24740", "3.61318"),
    ("upper_edge", True, True, 32, "2.53505", "2.54388", "2.47640"),
    ("upper_near", True, True, 32, "2.54664", "2.55722", "2.49320"),
    ("upper_middle", True, True, 32, "3.16756", "3.23581", "2.97911"),
    ("lower_middle", False, True, 32, "3.78344", "3.83340", "3.38637"),
    ("lower_central", False, True, 32, "3.89779", "3.92838", "3.37460"),
    ("lower_high", False, True, 32, "4.06474", "4.08938", "3.47619"),
    ("lower_edge", False, True, 32, "4.31944", "4.33883", "3.69746"),
    ("upper_edge", True, False, 64, "2.53750", "2.55622", "2.48312"),
    ("upper_edge", True, True, 64, "2.53519", "2.54366", "2.47665"),
    ("lower_high", False, False, 64, "4.00408", "4.04893", "3.39942"),
    ("lower_high", False, True, 64, "4.06668", "4.08778", "3.47348"),
)

# Trilinearly refined 64-cube geometries. Stiff-core rows bound shear above,
# soft-core rows bound it below. Each row includes the original proposal digest.
INWARD_FILE = "spatial_inward_tenfold.npz"
INWARD = {
    "h10lA_cK-0.8": ("2.5608591","2.5664965","2.3758283","426e3993a2abc8a9d53ad7f78bd9865b6c7508dc2faac14d7a7dc853a5faaf9a"),
    "h10lA2_cK-0.77": ("2.6193362","2.6312228","2.4110404","826d177cfa1b74f5a47369e9cedd1957d9efc43f176ddc7eac8a9b1b751153e7"),
    "h10lA2_cK-0.6": ("2.7674267","2.8077503","2.4919454","f7f5d113feb4158f7aa37ce806ab004c1966937421296cfb9ff54cd6abde1755"),
    "h10lA2_cK-0.9": ("2.9437132","2.9993593","2.5862752","8fbaa3068a90d072f787629e1ac7a21168eeeb08a2007e7c6cb6bb13bec41142"),
    "h10lA_cK-1.2": ("3.3551896","3.3970060","2.7865043","90675e2863082cfe0d536c48d6b5bbaafda1464a5d0a87b8d3dafce13d391afe"),
    "h10lA_cK-1.6": ("3.5421359","3.5898245","2.8999202","6942b362f5db5a78a36ff0fd3ee8c9e1be3354c9e844d24089c416eab7549c51"),
    "h10lA_cK-2.5": ("3.7044371","3.7561904","3.0503368","e59a3ca6bcb88bf69419c6f969d22ac60810d47e67a7624c12e288f48d837148"),
    "h10uB_cK1.6": ("3.0023543","3.0277744","3.0814172","9e5eb287e87ea4c350907e322aaee58852611926fa83763ae3d5bc6eadb2796e"),
    "h10uB3_cK1.36": ("3.0887313","3.1155838","3.1675986","9f079a8baeb9938f1f53760bfe64742c54247a486ae36e3298e77a3dce73c0fb"),
    "h10uB_cK1.3": ("3.4965356","3.5161058","3.4447066","51aa66fef9f256bb50e82c7bfda42a912ca8f943e346cb4677ee62955a262e7a"),
    "h10uB_cK1.15": ("4.3359014","4.3473434","4.0676178","66eae2f9c453488fd3adcb37b23b2a8e788eb1dc3d52d49d86b7b1a9f3adf6cc"),
}


def import_inward():
    from hashlib import sha256
    import numpy as np
    from verify_spatial_support_cells import quantize
    here = Path(__file__).resolve().parent
    partner = here.parent/"milton-14-clean-fable"/"tools"/"runs_xpu3d"
    records = {}
    for name, row in INWARD.items():
        source = partner/(name+".npz")
        assert sha256(source.read_bytes()).hexdigest() == row[-1]
        for tag, values in zip(("density","atoms","mass"), quantize(source)):
            records[name+"_"+tag] = values
    target = here/INWARD_FILE
    temp = target.with_suffix(".new.npz")
    np.savez_compressed(temp, **records)
    temp.replace(target)


def check_inward(name):
    from verify_spatial_support_cells import load
    from verify_spatial_support_elasticity import voxel_energies
    hard = name.startswith("h10l")
    a,b,s,_ = INWARD[name]
    k0,k1,m = voxel_energies(load(name,INWARD_FILE), hard, True,
                              contrast=10, n=64, lower_shear=not hard)
    assert float(a)<k0<=k1<float(b) and (m<float(s) if hard else m>float(s))
    print("Verified",name,flush=True)


def endpoint_mix(upper, bulk):
    i = 2 if upper else 1
    a,b = (LEFT[0],LEFT[i]),(RIGHT[0],RIGHT[i])
    return at_bulk(3,a,b,bulk)


@lru_cache(maxsize=2)
def knots(inward=True):
    result = [[(edge[0],edge[i]) for edge in (LEFT,RIGHT)] for i in (1,2)]
    rows = [(hard,kl,ku,s) for _,hard,_,_,kl,ku,s in CELLS]
    if inward:
        rows.extend((name.startswith("h10u"),*row[:3]) for name,row in INWARD.items())
    for upper,kl,ku,s in rows:
        k,m = F(ku if upper else kl),F(s)
        assert LEFT[0]<k<RIGHT[0]
        if upper:
            # Raise the grain bulk to ku using the upper right edge. Common-bulk
            # interpolation with the lower witness then reaches m exactly.
            assert endpoint_mix(False,k)<=m<=RIGHT[2]
        else:
            assert LEFT[1]<=m<=endpoint_mix(True,k)
        result[upper].append((k,m))
    return tuple(tuple(sorted(nodes)) for nodes in result)


@lru_cache(maxsize=2048)
def section(bulk, inward=True):
    k = F(bulk)
    if not LEFT[0]<=k<=RIGHT[0]:
        raise ValueError("Bulk lies outside the two sharp bulk endpoints")
    ends = []
    for index,(nodes,extreme) in enumerate(zip(knots(inward),(min,max))):
        values = [m for x,m in nodes if x==k]
        for a,b in combinations(nodes,2):
            if a[0]<k<b[0]:
                values.extend((angular_join(3,a,b,k)[index],angular_join(3,b,a,k)[index]))
        ends.append(extreme(values))
    return tuple(ends)


@lru_cache(maxsize=2)
def rational_wave_family(upper):
    from verify_envelope import ordered_wave_family
    base,family = ordered_wave_family((10,10),(1,1),upper)
    return F(base),tuple(tuple(tuple(map(F,row)) for row in pencil) for pencil in family)


@lru_cache(maxsize=None)
def outer(bulk):
    """Two admissible rational-direction tests enclosing all four-test shears."""
    from planar_translation_vertices import inverse_shift
    x = inverse_shift(F(1,2),F(10),F(1),F(bulk))
    ends = []
    for upper in (False,True):
        base,family = rational_wave_family(upper)
        h = F(40,3)-x if upper else F(1,12)-1/(9*x)
        gain = F(0)
        if h:
            rows = [tuple(a+h*b for a,b in zip(c,s)) for c,s in family]
            numeric = [tuple(map(float,row)) for row in rows]
            def maximum(t):
                return max(a+t*(b+t*c) for a,b,c in numeric)
            left,right = -10000.,10000.
            for _ in range(90):
                a,b = (2*left+right)/3,(left+2*right)/3
                if maximum(a)<maximum(b):
                    right = b
                else:
                    left = a
            direction = F(round(10**7*(left+right)/2),10**7)
            denom = max(a+direction*(b+direction*c) for a,b,c in rows)
            assert denom>0
            gain = h/denom
        y = 1/(10*(base+gain)-F(1,10)) if upper else 5*(base+gain)/2-1
        ends.append(shifted(F(1,2),F(10),F(1),y))
    return tuple(ends)


def coverage(fraction, start=None, stop=None):
    start = LEFT[0] if start is None else F(start)
    stop = RIGHT[0] if stop is None else F(stop)
    nodes = sorted({start,stop}|{k for row in knots() for k,_ in row if start<k<stop})
    @lru_cache(maxsize=None)
    def bounds(k):
        return section(k),outer(k)
    stack = [(a,b,0) for a,b in zip(nodes,nodes[1:])]
    count = 0
    while stack:
        a,b,depth = stack.pop()
        ia,oa = bounds(a)
        ib,ob = bounds(b)
        width = min(ia[1],ib[1])-max(ia[0],ib[0])
        if width>fraction*(ob[1]-oa[0]):
            count += 1
            continue
        assert depth<24,(a,b,fraction)
        c = (a+b)/2
        stack.extend(((a,c,depth+1),(c,b,depth+1)))
    return count


def check_sections():
    from finite_staircase_sections import edge
    soft,stiff = (F(1),F(1)),(F(10),F(10))
    left = edge(3,soft,stiff,F(1,2),certified_cells=True)
    right = edge(3,stiff,soft,F(1,2),certified_cells=True)
    assert left[0]==LEFT[0] and right[0]==RIGHT[0]
    for actual,used in ((left,LEFT),(right,RIGHT)):
        assert actual[1]<=used[1]<=used[2]<=actual[2]
    rows = (
        ("318/125","2.36313","2.47706","2.3590733","2.5282444"),
        ("3","2.69088","2.88298","2.4513670","3.4799851"),
        ("7/2","3.04555","3.32273","2.5899913","3.8545484"),
        ("813/200","3.45667","3.82321","2.8602935","4.0621855"),
        ("169/40","3.60776","3.96595","3.0103010","4.1022259"),
    )
    for row in rows:
        k,l,h,a,b = map(F,row)
        il,ih = section(k)
        ol,oh = outer(k)
        assert a<=ol<=il<=l<h<=ih<=oh<=b
        print(k,float(l),float(h),flush=True)
    for fraction,start in ((F(".1867"),LEFT[0]),(F(".289"),(LEFT[0]+3*RIGHT[0])/4)):
        print("Coverage",float(fraction),coverage(fraction,start),flush=True)
    span = RIGHT[0]-LEFT[0]
    for t, lo, hi, outer_low, outer_high, share in (
            (F(1,4),"2.609326","3.056666","2.4533682","3.4895757",".4317"),
            (F(1,2),"2.862778","3.443799","2.5835608","3.8447166",".4607"),
            (F(3,4),"3.307628","3.796511","2.7868627","4.0302792",".3931")):
        k = LEFT[0]+t*span
        a,b = section(k)
        c,d = outer(k)
        assert F(outer_low)<=c<=a<=F(lo)<F(hi)<=b<=d<=F(outer_high)
        assert b-a>F(share)*(d-c)
    a,b = section(F(7,2))
    assert a<=F("2.874468")<F("3.458327")<=b
    print("Whole range, 35.3 percent",coverage(F(".353")),flush=True)
    print("Central interval, 42 percent",coverage(F(".42"),LEFT[0]+span/4,LEFT[0]+3*span/5),flush=True)


def check_cells(selected=None):
    from verify_spatial_support_cells import load
    from verify_spatial_support_elasticity import voxel_energies
    for name,hard,refined,n,lo,hi,m in CELLS:
        if selected is not None and name!=selected:
            continue
        filename = "spatial_support_cells.npz" if name in ("first","middle") else "spatial_tenfold_cells.npz"
        kl,ku,shear = voxel_energies(load(name,filename),hard,refined,contrast=10,n=n)
        assert float(lo)<kl<=ku<float(hi) and (shear>float(m) if hard else shear<float(m))
        print(name,n,kl,ku,shear,flush=True)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cells",action="store_true")
    parser.add_argument("--cell",choices=sorted({row[0] for row in CELLS}))
    parser.add_argument("--inward-cell",choices=sorted(INWARD))
    parser.add_argument("--import-inward",action="store_true")
    args = parser.parse_args()
    if args.cells or args.cell:
        check_cells(args.cell)
    if args.import_inward:
        import_inward()
    if args.inward_cell:
        check_inward(args.inward_cell)
    check_sections()
