"""Admissible continuum energy bounds for planar cells of rank-two laminates."""

from fractions import Fraction as F
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path

import numpy as np

from finite_staircase_sections import PLANAR_COATED_TRIALS, at_bulk, shear_shift
from verify_graded_twofold import BOXES as RANK_ONE_BOXES, conforming_bounds


BOXES = {
    "near_min": ("1.40030781","1.40038222","1.36858232","1.36865333"),
    "left": ("1.40595116","1.40605268","1.37234304","1.37244096"),
    "middle": ("1.40931202","1.40938666","1.37459927","1.37467198"),
    "right": ("1.41917348","1.41925690","1.38011847","1.38019864"),
    "upper_080": ("1.40421148","1.40430370","1.37119341","1.37128170"),
    "upper_068": ("1.40692989","1.40701885","1.37313549","1.37322045"),
    "upper_060": ("1.41072835","1.41079578","1.37557229","1.37563722"),
    "upper_056": ("1.41420211","1.41424834","1.37762756","1.37767047"),
    "upper_045": ("1.42390197","1.42398282","1.38245733","1.38253632"),
    "upper_040": ("1.42708983","1.42717554","1.38386691","1.38395214"),
    "lower_030": ("1.41010725","1.41024617","1.36809942","1.36822364"),
    "lower_038": ("1.42255705","1.42262648","1.37281515","1.37287871"),
    "lower_042": ("1.42695350","1.42704947","1.37451626","1.37460658"),
}


def ply_projection(quadrant, tangent):
    assert np.all((0 <= quadrant) & (quadrant < 4)) and np.max(abs(tangent)) <= 415
    q = np.array([1,1j,-1,-1j])[quadrant]*(
        (1000000-tangent*tangent)+2000j*tangent)/(1000000+tangent*tangent)
    v = np.stack([np.ones_like(q.real),-q.real,-q.imag],axis=-1)
    return np.eye(3)-v[..., :, None]*v[..., None, :]/2


def pixel_tensor(label, strain, contrast=2, archive="planar_rank_two_cells.npz",soft_fraction=F(1,2)):
    with np.load(Path(__file__).with_name(archive)) as data:
        d,r,aq,at,bq,bt = data[label].astype(np.int64)
        matrix = int(data[label+"_matrix"])
    assert d.shape == (128,256) and matrix in (1,contrast)
    assert min(d.min(),r.min()) >= 0 and max(d.max(),r.max()) <= 4096
    soft_fraction=F(soft_fraction)
    core_fraction=1-soft_fraction if matrix==1 else soft_fraction
    assert int(d.sum()) == 4096*d.size*core_fraction
    th, rho = d[...,None,None]/4096, r[...,None,None]/4096
    first = ply_projection(aq,at)
    second = ply_projection(bq,bt)
    core = 1+contrast-matrix
    pencil = np.eye(3)/(core-matrix)+(1-th)/matrix*((1-rho)*first+rho*second)
    if not strain:
        pencil = pencil+th*np.eye(3)/matrix
    inverse = np.linalg.inv(pencil)
    assert np.max(abs(inverse)) < contrast*(contrast-1)+1e-6
    assert np.max(abs(pencil@inverse-np.eye(3))) < (5e-15 if contrast==2 else 1e-13)
    tensor = (matrix*np.eye(3)+th*inverse if strain
              else np.eye(3)/matrix-th*inverse/matrix**2)
    return {(i,j):tensor[...,i,j] for i in range(3) for j in range(i,3)}


def energy_bounds(label, refinement=None):
    if refinement is None:
        refined = {"left","middle","upper_080","upper_068","upper_060","upper_056","lower_030","lower_038"}
        refinement = 4 if label in refined else 2
    return conforming_bounds(lambda strain: pixel_tensor(label,strain),refinement,
                             2e-6 if refinement==4 else 4e-7)


def recipes(upper):
    """Shift and fraction bounds for each pair of bracketing cell enclosures."""
    if upper:
        boxes = [tuple(map(F,row)) for name,row in BOXES.items() if not name.startswith("lower")]
        boxes += [tuple(map(F,RANK_ONE_BOXES[key][:4])) for key in ("upper","middle")]
        ends = ((F(7,5),PLANAR_COATED_TRIALS[1,1,2,2]),(F(10,7),F(18,13)))
    else:
        boxes = [tuple(map(F,row)) for name,row in BOXES.items() if name.startswith("lower")]
        boxes += [tuple(map(F,RANK_ONE_BOXES["lower"][:4]))]
        ends = ((F(7,5),F(15,11)),(F(10,7),PLANAR_COATED_TRIALS[2,2,1,1]))
    boxes += [(k,k,m,m) for k,m in ends]
    return mixture_recipes(boxes,upper)


def mixture_recipes(boxes,upper,allow_decreasing=False):
    mi = 2 if upper else 3
    values = []
    for a in boxes:
        for b in boxes:
            if a[1] >= b[0] or (a[mi] >= b[mi] and not allow_decreasing):
                continue
            min_share = upper==(a[mi]<b[mi])
            ki = 1 if min_share else 0
            for matrix in (a,b):
                u = matrix[3 if min_share else 2]
                scale = (b[ki]+u)/(b[ki]-a[ki])
                shift = shear_shift(2,matrix[0 if upper else 1],matrix[mi])
                # At K the higher-bulk share is bounded by scale*(K-a[ki])/(K+u).
                # Inserting that into the shifted shear mean gives a linear fraction.
                slope = scale*(1/(b[mi]+shift)-1/(a[mi]+shift))
                linear = 1/(a[mi]+shift)+slope
                constant = u/(a[mi]+shift)-slope*a[ki]
                values.append((a[1],b[0],u,linear,constant,shift))
    return values


UPPER,LOWER = recipes(True),recipes(False)


def direct_band(bulk,lower=LOWER,upper=UPPER):
    def candidates(paths):
        return ((bulk+u)/(linear*bulk+constant)-shift
                for left,right,u,linear,constant,shift in paths if left<=bulk<=right)
    return min(candidates(lower)),max(candidates(upper))


KNOTS = sorted({F(7,5),F(10,7)} | {F(x) for row in (*BOXES.values(),*RANK_ONE_BOXES.values())
                                    for x in row[:2]})
KNOT_BANDS = {bulk:direct_band(bulk) for bulk in KNOTS}


@lru_cache(maxsize=None)
def section(bulk):
    bulk = F(bulk)
    if not KNOTS[0] <= bulk <= KNOTS[-1]:
        raise ValueError("Bulk outside the exact twofold interval")
    if bulk in KNOT_BANDS:
        return KNOT_BANDS[bulk]
    j = bisect_right(KNOTS,bulk)
    a,b = KNOTS[j-1:j+1]
    direct = direct_band(bulk)
    values = []
    for side in (0,1):
        one,two = (a,KNOT_BANDS[a][side]),(b,KNOT_BANDS[b][side])
        values.append((direct[side],at_bulk(2,one,two,bulk),at_bulk(2,two,one,bulk)))
    return min(values[0]),max(values[1])


def outer_section(bulk):
    return (94-35*bulk)/(82-35*bulk),2*(44*bulk-59)/(62*bulk-83)


def check_sections():
    """Cover all real bulks by exact intervals with a common attained shear band."""
    reported = [("3501/2500","1.36379977","1.36859437"),
                ("981/700","1.36421985","1.36929163"),
                ("99/70","1.36946084","1.37762559"),
                ("713/500","1.37421989","1.38340627")]
    for bulk,low,high in reported:
        a,b = section(F(bulk))
        assert a < F(low) < F(high) < b
    cells = 0
    stack = [(a,b,0) for a,b in zip(KNOTS,KNOTS[1:])]
    while stack:
        a,b,depth = stack.pop()
        alo,ahi = section(a)
        blo,bhi = section(b)
        width = min(ahi,bhi)-max(alo,blo)
        outer_width = outer_section(b)[1]-outer_section(a)[0]
        if width > F(907,1000)*outer_width:
            cells += 1
        else:
            assert depth < 20
            middle = (a+b)/2
            stack.extend(((a,middle,depth+1),(middle,b,depth+1)))
    print("Verified over 90.7 percent of the shear comparison at every bulk on",cells,"intervals.")


if __name__ == "__main__":
    import sys
    labels = [] if sys.argv[1:] == ["--sections"] else (sys.argv[1:] or BOXES)
    for label in labels:
        (kl,ku),(ml,mu) = energy_bounds(label)
        lower,upper,shear_low,shear_high = map(float,BOXES[label])
        assert lower < kl <= ku < upper and shear_low < ml <= mu < shear_high
        print(label,(kl,ku),(ml,mu),flush=True)
    if not sys.argv[1:] or sys.argv[1:] == ["--sections"]:
        check_sections()
