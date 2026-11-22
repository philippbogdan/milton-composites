"""Certified planar interior sections for equal parts of (2,1) and (1,2)."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np

from finite_staircase_sections import at_bulk, edge
from verify_graded_twofold import conforming_bounds
from verify_planar_rank_two_cells import direct_band, mixture_recipes, ply_projection
from verify_planar_tenfold_cells import save_cells


FILE = "planar_opposed_cells.npz"
SOURCES = {
    "upper_mid": ("A_sM1_cK-0.65",1), "upper_left": ("A_sM1_cK-0.6",1),
    "upper_near": ("A_sM1_cK-0.55",1), "upper_edge": ("A_sM1_cK0.5",1),
    "lower_mid": ("B_sM-1_cK0.44",2), "lower_right": ("B_sM-1_cK0.4",2),
    "lower_far": ("B_sM-1_cK0.37",2), "lower_near": ("B_sM-1_cK0.33",2),
    "lower_edge": ("B_sM-1_cK0",2),
}
BOXES = {
    "upper_mid": ("1.41154955","1.41180638","1.37754080","1.37777932"),
    "upper_left": ("1.40433389","1.40450589","1.38178183","1.38194487"),
    "upper_near": ("1.40075852","1.40088712","1.38390444","1.38402814"),
    "upper_edge": ("1.40004290","1.40016071","1.38424876","1.38436137"),
    "lower_mid": ("1.41635064","1.41651505","1.36821227","1.36835569"),
    "lower_right": ("1.42081563","1.42096118","1.36646523","1.36659345"),
    "lower_far": ("1.42451718","1.42464787","1.36506784","1.36518461"),
    "lower_near": ("1.42694925","1.42706134","1.36419582","1.36429791"),
    "lower_edge": ("1.42833738","1.42844603","1.36376305","1.36386520"),
}


def tensor(label,strain,contrast=2,archive=FILE):
    with np.load(Path(__file__).with_name(archive)) as data:
        d,r,aq,at,bq,bt = data[label].astype(np.int64)
        m = int(data[label+"_matrix"])
    assert min(d.min(),r.min())>=0 and max(d.max(),r.max())<=4096
    assert d.shape==(128,256) and d.sum()==2048*d.size and m in (1,contrast)
    th,rho = d[...,None,None]/4096,r[...,None,None]/4096
    mat = np.array([1+contrast-m,m,m])
    inv = 1/mat
    identity = np.eye(3)
    vv = 2*(identity-(1-rho)*ply_projection(aq,at)-rho*ply_projection(bq,bt))
    green = np.diag(inv)-inv[:,None]*vv*inv/(inv[0]+inv[1])
    pencil = np.diag(1/(1+contrast-2*mat))+(1-th)*green
    if not strain:
        pencil += th*np.diag(inv)
    reverse = np.linalg.inv(pencil)
    assert np.max(abs(reverse))<contrast*(contrast-1)+.000001
    assert np.max(abs(pencil@reverse-identity))<(1e-14 if contrast==2 else 1e-12)
    C = (np.diag(mat)+th*reverse if strain
         else np.diag(inv)-th*inv[:,None]*reverse*inv)
    return {(i,j):C[...,i,j] for i in range(3) for j in range(i,3)}


def bounds(label):
    return conforming_bounds(lambda strain:tensor(label,strain),1,2e-6)


@lru_cache(maxsize=1)
def recipes():
    from verify_aligned_honeycomb_edge import attained_with_tiles
    phases = ((F(2),F(1)),(F(1),F(2)))
    edges = [edge(2,a,b,F(1,2),statistic=attained_with_tiles,certified_cells=True)
             for a,b in (phases,phases[::-1])]
    paths = []
    for upper in (False,True):
        boxes = [tuple(map(F,row)) for name,row in BOXES.items() if upper!=name.startswith("lower")]
        for k,low,high in edges:
            m = high if upper else low
            boxes.append((k,k,m,m))
        paths.append(mixture_recipes(boxes,upper,allow_decreasing=True))
    return paths


@lru_cache(maxsize=1)
def knots():
    ks = {F(7,5),F(10,7)}|{F(x) for row in BOXES.values() for x in row[:2]}
    return [(k,*direct_band(k,*recipes())) for k in sorted(ks)]


@lru_cache(maxsize=None)
def section(k):
    low,high = direct_band(k,*recipes())
    for left,right in zip(knots(),knots()[1:]):
        if left[0]<=k<=right[0]:
            for one,two in ((left,right),(right,left)):
                low = min(low,at_bulk(2,(one[0],one[1]),(two[0],two[1]),k))
                high = max(high,at_bulk(2,(one[0],one[2]),(two[0],two[2]),k))
            return low,high
    raise ValueError("Bulk outside the opposed twofold interval")


def outer(k):
    return (71*k-95)/(53*k-71),2*(23*k-70)/(11*k-70)


def check_sections():
    from finite_staircase_sections import necessary_interval
    from verify_planar_tenfold_cells import coverage
    for k,lo,hi in [(F(703,500),"1.37257138","1.38094282"),
                    (F(99,70),"1.36924521","1.37630289"),
                    (F(713,500),"1.36468755","1.36982890")]:
        a,b = section(k)
        assert a<=F(lo)<F(hi)<=b
        assert outer(k)==necessary_interval(2,(2,1),(1,2),F(1,2),k)
    count=coverage(F(7,5),F(10,7),F(".849"),grid=knots(),inside=section,comparison=outer)
    print("Opposed twofold phases exceed 84.9 percent at every bulk on",count,"intervals",flush=True)


if __name__=="__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--import-dir")
    parser.add_argument("--sections",action="store_true")
    parser.add_argument("labels",nargs="*")
    args = parser.parse_args()
    if args.import_dir:
        save_cells(args.import_dir,args.labels,sources=SOURCES,destination=FILE,prefix="oppr2")
    for name in args.labels or ([] if args.sections else SOURCES):
        (kl,ku),(ml,mu) = bounds(name)
        a,b,c,d = map(float,BOXES[name])
        assert a<kl<=ku<b and c<ml<=mu<d
        print(name,kl,ku,ml,mu,flush=True)
    if args.sections or not args.labels:
        check_sections()
