"""Continuum strain and stress bounds for planar coatings at tenfold contrast."""

from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache

import numpy as np

from verify_graded_twofold import conforming_bounds
from verify_planar_rank_two_cells import direct_band, mixture_recipes, pixel_tensor


FILE = "planar_tenfold_cells.npz"
SOURCES = {
    "upper_mid": ("B_sM1_cK0.4",10),
    "upper_left": ("B_sM1_cK0.5",10),
    "upper_right": ("B_sM1_cK0.3",10),
    "upper_far": ("B_sM1_cK0.2",10),
    "lower_right": ("B_sM-1_cK-0.08",10),
    "lower_far": ("B_sM-1_cK-0.18",10),
    "near_min": ("A_sM1_cK3",1),
    "edge_015": ("A_sM1_cK1.5",1),
    "edge_009": ("A_sM1_cK0.9",1),
    "continuation_250": ("Bc_sM1_cK2.5",10),
    "continuation_150": ("Bc_sM1_cK1.5",10),
    "continuation_100": ("Bc_sM1_cK1",10),
    "continuation_070": ("Bc_sM1_cK0.7",10),
    "lower_center": ("Bc_sM-1_cK-0.02",10),
}

BOXES = {
    "upper_mid": ("3.358338","3.364617","2.900074","2.906218"),
    "upper_left": ("3.207915","3.214783","2.803271","2.810318"),
    "upper_right": ("3.538713","3.546114","2.962995","2.969308"),
    "upper_far": ("3.789993","3.797554","3.018559","3.025018"),
    "lower_right": ("3.911390","3.916019","2.293020","2.295234"),
    "lower_far": ("4.120884","4.124868","2.313046","2.315097"),
    "near_min": ("2.384999","2.386573","2.108173","2.109399"),
    "edge_015": ("2.389510","2.391151","2.115643","2.117025"),
    "edge_009": ("2.437672","2.440484","2.170663","2.173773"),
    "continuation_070": ("3.015738","3.022338","2.783584","2.790545"),
    "continuation_250": ("2.482868","2.486166","2.200637","2.204340"),
    "continuation_150": ("2.592467","2.597528","2.347251","2.352804"),
    "continuation_100": ("2.871458","2.878097","2.657089","2.664490"),
    "lower_center": ("3.493539","3.497801","2.251506","2.253972"),
}


def interpolate(values):
    nx,ny = values.shape
    x,y = np.arange(128)*nx/128,np.arange(256)*ny/256
    i,j = x.astype(int),y.astype(int)
    dx,dy = (x-i)[:,None],(y-j)[None,:]
    def nodes(a,b):
        return values[np.ix_((i+a)%nx,(j+b)%ny)]
    return ((1-dx)*((1-dy)*nodes(0,0)+dy*nodes(0,1))
            +dx*((1-dy)*nodes(1,0)+dy*nodes(1,1)))


def save_cells(directory,labels=None,*,sources=SOURCES,destination=FILE,prefix="c10r2",soft_fraction=F(1,2)):
    archive = Path(__file__).with_name(destination)
    soft_fraction=F(soft_fraction)
    cells = {}
    if labels and archive.exists():
        with np.load(archive) as prior:
            cells.update(prior)
    for label in labels or sources:
        source,matrix = sources[label]
        with np.load(Path(directory)/(prefix+source+".npz")) as raw:
            theta = interpolate(raw["theta"].astype(float))
            mean = theta.mean()
            core_fraction=1-soft_fraction if matrix==1 else soft_fraction
            f=float(core_fraction)
            theta = theta*(f/mean) if mean>f else 1-(1-theta)*((1-f)/(1-mean))
            scaled = 4096*theta
            density = np.floor(scaled).astype(int)
            target=4096*density.size*core_fraction
            assert target.denominator==1
            diff = int(target)-density.sum()
            assert 0<=diff<=density.size
            if diff:
                density.ravel()[np.argsort((scaled-density).ravel())[-diff:]] += 1
            arrays = [density,np.rint(4096*interpolate(raw["rho"].astype(float)))]
            for name in ("alpha","beta"):
                direction = interpolate(np.exp(2j*raw[name].astype(float)))
                angle = np.angle(direction)
                quadrant = np.rint(angle/(np.pi/2)).astype(int)
                tangent = np.rint(1000*np.tan((angle-quadrant*np.pi/2)/2))
                arrays.extend((quadrant%4,tangent))
        cells[label] = np.stack(arrays).astype(np.int16)
        cells[label+"_matrix"] = matrix
    updated = archive.with_suffix(".new.npz")
    np.savez_compressed(updated,**cells)
    updated.replace(archive)


def bounds(label,refinement=1):
    return conforming_bounds(lambda strain: pixel_tensor(label,strain,10,FILE),
                             refinement,2e-5,contrast=10)


@lru_cache(maxsize=1)
def recipes():
    from finite_staircase_sections import edge
    from verify_aligned_honeycomb_edge import attained_with_tiles
    phases = ((F(1),F(1)),(F(10),F(10)))
    edges = [edge(2,a,b,F(1,2),statistic=attained_with_tiles,certified_cells=True)
             for a,b in (phases,phases[::-1])]
    choices = []
    for upper in (False,True):
        boxes = [tuple(map(F,row)) for name,row in BOXES.items()
                 if upper!=name.startswith("lower")]
        for k,low,high in edges:
            shear = high if upper else low
            boxes.append((k,k,shear,shear))
        choices.append(mixture_recipes(boxes,upper))
    return choices


@lru_cache(maxsize=1)
def knots():
    bulks = {F(31,13),F(130,31)} | {F(v) for row in BOXES.values() for v in row[:2]}
    return [(k,*direct_band(k,*recipes())) for k in sorted(bulks)]


@lru_cache(maxsize=1)
def joining_points():
    by_bulk = {k:(lo,hi) for k,lo,hi in knots()}
    left,right = min(by_bulk),max(by_bulk)
    lower = [left,F(BOXES["lower_far"][0]),right]
    upper = [left,*[F(BOXES[name][1]) for name in
                    ("edge_009","continuation_150","continuation_100","continuation_070")],right]
    return ([(k,by_bulk[k][0]) for k in lower],[(k,by_bulk[k][1]) for k in upper])


@lru_cache(maxsize=None)
def section(k):
    from finite_staircase_sections import angular_join, at_bulk
    low,high = direct_band(k,*recipes())
    for left,right in zip(knots(),knots()[1:]):
        if left[0]<=k<=right[0]:
            for one,two in ((left,right),(right,left)):
                low = min(low,at_bulk(2,(one[0],one[1]),(two[0],two[1]),k))
                high = max(high,at_bulk(2,(one[0],one[2]),(two[0],two[2]),k))
            for index,nodes in enumerate(joining_points()):
                for a,b in zip(nodes,nodes[1:]):
                    if a[0]<=k<=b[0]:
                        if index:
                            high = max(high,angular_join(2,a,b,k)[1])
                        else:
                            low = min(low,angular_join(2,b,a,k)[0])
                        break
            return low,high
    raise ValueError("Bulk outside the tenfold interval")


def outer(k):
    return (403*k-7990)/(403*k-4426),10*(1168*k-2455)/(3346*k-6415)


def coverage(lo,hi,target,*,grid=None,inside=section,comparison=outer):
    cuts = [lo]+[k for k,_,_ in (knots() if grid is None else grid) if lo<k<hi]+[hi]
    stack = [(a,b,0) for a,b in zip(cuts,cuts[1:])]
    count = 0
    while stack:
        a,b,i = stack.pop()
        al,ah = inside(a)
        bl,bh = inside(b)
        la,ua = comparison(a)
        lb,ub = comparison(b)
        if min(ah,bh)-max(al,bl)>target*(max(ua,ub)-min(la,lb)):
            count += 1
        else:
            assert i<24, (a,b,target)
            m = (a+b)/2
            stack.extend(((a,m,i+1),(m,b,i+1)))
    return count


def check_sections():
    from finite_staircase_sections import elastic, gaussian_sums, moment_data, necessary_interval
    left,right = F(31,13),F(130,31)
    mid = (left+right)/2
    for k in (left,F(13,4),mid,F(10,3),F(7,2),F(4),F(33,8),right):
        assert outer(k)==necessary_interval(2,(1,1),(10,10),F(1,2),k)
    for k,lo,hi in [(mid,"2.193761","2.886099"),(F(10,3),"2.2009926","2.9026204"),
                    (F(7,2),"2.226910","2.964547"),(F(4),"2.298936","3.141902"),
                    (F(33,8),"2.3159572","3.1844672")]:
        a,b = section(k)
        assert a<=F(lo)<F(hi)<=b
    z = F("0.914214")
    assert (z+F(1,2))**2>2
    data = moment_data(F(10),F(10),F(1,2),z,2)
    bound = elastic(F(10),F(1),F(1,2),*data[:2],gaussian_sums(*data)[1])
    assert bound>F("2.33130151")>F("2.331")>section(right)[0]
    for lo,hi,required in [(left,right,".538"),(mid,right,".7945"),(F(7,2),right,".8181"),
                           (F(4),right,".9215"),(F(33,8),right,".955")]:
        print("Bulk range",lo,hi,"attained fraction above",required,
              "on",coverage(lo,hi,F(required)),"intervals",flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("labels",nargs="*")
    parser.add_argument("--import-dir",type=Path)
    parser.add_argument("--refinement",type=int,choices=(1,2),default=1)
    parser.add_argument("--sections",action="store_true")
    args = parser.parse_args()
    if args.import_dir:
        save_cells(args.import_dir,args.labels)
    for name in args.labels or ([] if args.sections else SOURCES):
        (kl,ku),(ml,mu) = bounds(name,args.refinement)
        a,b,c,d = map(float,BOXES[name])
        assert a<kl<=ku<b and c<ml<=mu<d
        print(name,(kl,ku),(ml,mu),flush=True)
    if args.sections or not args.labels:
        check_sections()
