"""Finite spatial bulk sections and uniform coverage from certified angular cells."""

from fractions import Fraction as Q
from functools import lru_cache

from spatial_hexagon_cancellation import refined_recipe
from finite_staircase_sections import at_bulk, edge, shear_shift, shifted


# Each grain has a bulk enclosure and a one-sided bound on its shear.
GRAIN_BOXES = {
    ("first",True,"smooth"): ("1.41236512","1.41237153","1.40246951"),
    ("middle",True,"smooth"): ("1.41419864","1.41420569","1.40410843"),
    ("finite_hard",True,"smooth"): ("1.41645622","1.41646572","1.40595167"),
    ("broad",True,"voxels"): ("1.41963729","1.42065885","1.40892442"),
    ("broad",True,"refined voxels"): ("1.41836599","1.41874619","1.40768558"),
    ("finite_hard",True,"voxels"): ("1.41840184","1.41922758","1.40797779"),
    ("first",False,"smooth"): ("1.43938571","1.43939237","1.42068265"),
    ("middle",False,"smooth"): ("1.43766504","1.43767235","1.41883605"),
    ("finite_soft",False,"smooth"): ("1.43509397","1.43510323","1.41708385"),
    ("broad",False,"voxels"): ("1.43146870","1.43249745","1.41421516"),
    ("broad",False,"refined voxels"): ("1.43345695","1.43384054","1.41542674"),
    ("finite_soft",False,"voxels"): ("1.43192058","1.43267724","1.41457580"),
}
UPPER_GRAINS = [box for (_,stiff,_),box in GRAIN_BOXES.items() if stiff]
LOWER_GRAINS = [box for (_,stiff,_),box in GRAIN_BOXES.items() if not stiff]
LOWER_GRAINS.append(("1.43615230","1.43663893","1.41796009"))

# At each rightward-rounded abscissa the listed ordinate is attained by
# interpolation with (1,1) and then with the diagonal at that abscissa.
UPPER_ANGLES = sorted(tuple(map(Q,row)) for row in [
    (0,".6904495"),(".01816",".71891"),(".03019",".73616"),(".03301",".73464"),
    (".06606",".78162"),(".11052",".79617"),(".14600",".83644"),(".16637",".82641"),
    (".19589",".83827"),(".28752",".85473"),(".29650",".87865"),
    (".01152",".71003"),(".02140",".73567"),(".05466",".77988"),(".12834",".83528"),(".33194",".90070"),
    (".27355",".88916"),(".26338",".88803"),(".11634",".82775"),(".04850",".77376"),
    (".29622",".90209"),(".13838",".84921"),(".29282",".90733"),(".13407",".85001"),
    ("14579/19200",1),("40487753/71820000",1),(1-Q(refined_recipe()["X"]),1),(1,1)])


def angular_upper(z):
    # Use all chords to keep the constructions from weaker vertices as well.
    return max(y+(z-a)*(w-y)/(b-a) for i,(a,y) in enumerate(UPPER_ANGLES)
               for b,w in UPPER_ANGLES[i+1:] if a<=z<=b)


def weak_band(sign,d,u):
    """Attained physical shear interval at normalized bulk shift u, in low-shear units."""
    B = Q(512,1715)
    A = Q(242,343)+sign*Q(12,49)
    base = 1+d/(2*(1+9*d/35))
    v = u*(1+d)/(1+d*u)
    low = A*v+B*(1-angular_upper(1-v))
    high = A*u+B*angular_upper(u)
    if sign==1:
        factor = (1+9*d/35)**2
        low,high = low/factor,high/(factor*(1+d))
    else:
        if d>=1:
            return None
        error = Q(18,7)*d/(1-d)
        low,high = low+error,high-error
    if low>high:
        return None
    return base+d**3*low/20,base+d**3*high/20


def uniform_outer():
    from planar_translation_vertices import inverse_shift
    from spatial_four_tests import build_test
    d = Q(1,1000)
    base = 1+d/(2*(1+9*d/35))
    B = Q(512,1715)
    for sign in (1,-1):
        phase = (1+sign*d,1+d)
        A = Q(242,343)+sign*Q(12,49)
        low,high = [build_test(t,phase,(1,1)) for t in ("L","U")]
        lower_margin = Q(11,10000) if sign==1 else Q(1,1000)
        upper_margin = Q(2,1000)-lower_margin
        separate = [shifted(Q(1,2),Q(1),1+d,shear_shift(3,k,m)) for k,m in
                    ((min(1,phase[0]),Q(1)),(max(1,phase[0]),1+d))]
        for i in range(400):
            a,b = Q(i,400),Q(i+1,400)
            mx = base+(A*b+B+upper_margin)*d**3/20
            mn = base+(A*a-lower_margin)*d**3/20
            # Give each experiment its most favorable bulk in this bin.
            assert mx>=separate[1] or not high.accepts(4*(1+d*b)/3,inverse_shift(Q(1,2),1+d,Q(1),mx)), (sign,i,"upper")
            assert mn<=separate[0] or not low.accepts(4*(1+d*a)/3,inverse_shift(Q(1,2),1+d,Q(1),mn)), (sign,i,"lower")
        print("Verified upper and lower translations on all 400 bins, bulk sign",sign,flush=True)


def width_lower(y,sign,L):
    """Fraction of the four-test shear width on the whole central bulk interval."""
    d,B = Q(1,1000),Q(512,1715)
    A = Q(242,343)+sign*Q(12,49)
    slope = (1-y)/(1-2*L)
    width = B*y-(A+B*slope)*d/4
    if sign==1:
        width = (width-(A+B)*d/(1+d))/(1+9*d/35)**2
    else:
        width -= 2*Q(18,7)*d/(1-d)
    return width/(B+A/400+Q(2,1000))


def spectral_coverage(y,sign,L,d):
    """Coverage of the explicit finite spectral outer band, uniform down to zero contrast."""
    A,B = Q(242,343)+sign*Q(12,49),Q(512,1715)
    width = B*y-(A+B*(1-y)/(1-2*L))*d/4
    if sign==1:
        return (width-(A+B)*d/(1+d))/(B+A*(d/4+d/(1+d)))
    error = 2*Q(18,7)*d/(1-d)
    return (width-error)/(B+A*d/4+error)


def check_widths():
    assert (Q(5)+3*Q("5.4772"))**2/(2*35**2)>Q(".1874")
    assert Q("5.4772")**2<30
    assert angular_upper(Q(".1664"))>Q(".8264") and angular_upper(Q(".18"))>Q(".8318")
    d = Q(1,1000)
    assert Q(1,6)>Q(".1664") and 5*(1+d)/(6+5*d)<1-Q(".1664")
    for L,y,positive,opposed in [(Q(0),Q(".6904495"),".675",".665"),
            (Q(".1664"),Q(".84216"),".8246",".8158"),(Q(".18"),Q(".84597"),".8283",".8196"),
            (Q(".2965"),Q(".85299"),".8352",".8265")]:
        assert angular_upper(L)+angular_upper(1-L)-1>=y
        assert width_lower(y,1,L)>Q(positive) and width_lower(y,-1,L)>Q(opposed)
    for sign,wide,central in [(1,".8413",".8521"),(-1,".8389",".8497")]:
        assert spectral_coverage(Q(".84216"),sign,Q(".1664"),Q(1,10000))>Q(wide)
        assert spectral_coverage(Q(".85299"),sign,Q(".2965"),Q(1,10000))>Q(central)
    assert Q(".7")*(1+d)/(1+Q(".7")*d) < 1-Q(".2965")


@lru_cache(maxsize=1)
def ordinary_edges():
    soft,hard = (1,1),(2,2)
    return edge(3,soft,hard,Q(1,2)),edge(3,hard,soft,Q(1,2))


def grain_witness(K,box,ascending_side):
    """One-sided shear found by mixing an uncertain grain with either exact edge."""
    lo,hi,shear = map(Q,box)
    left,right = ((row[0],row[2 if ascending_side else 1]) for row in ordinary_edges())
    grain = (hi if ascending_side else lo,shear)
    def mix(edge,k):
        return at_bulk(3,edge,grain,k)
    if K<=lo:
        return mix(left,K)
    if K>=hi:
        return mix(right,K)
    # Mix the witnesses at the two ends. Every resulting shear lies between
    # the two actual input shears, and the bulk moves continuously.
    low_end,high_end = mix(left,lo),mix(right,hi)
    return min(low_end,high_end) if ascending_side else max(low_end,high_end)


def direct_ordinary_band(K):
    return (min(grain_witness(K,box,False) for box in LOWER_GRAINS),
            max(grain_witness(K,box,True) for box in UPPER_GRAINS))


@lru_cache(maxsize=1)
def ordinary_knots():
    bulks = {Q(24,17),Q(36,25)}
    for lo,hi,_ in UPPER_GRAINS+LOWER_GRAINS:
        bulks.update((Q(lo),Q(hi)))
    return [(k,*direct_ordinary_band(k)) for k in sorted(bulks)]


def ordinary_band(K):
    """Reach prescribed bulk with the grains and interpolate both sides of each knot."""
    low,high = direct_ordinary_band(K)
    for left,right in zip(ordinary_knots(),ordinary_knots()[1:]):
        if left[0]<=K<=right[0]:
            for one,two in ((left,right),(right,left)):
                low = min(low,at_bulk(3,(one[0],one[1]),(two[0],two[1]),K))
                high = max(high,at_bulk(3,(one[0],one[2]),(two[0],two[2]),K))
            return low,high
    raise ValueError("Bulk outside the ordinary twofold interval")


def ordinary_coverage(fraction):
    from planar_translation_vertices import inverse_shift
    from verify_envelope import shear_envelope
    @lru_cache(maxsize=None)
    def endpoints(k):
        outer_shift = shear_envelope(inverse_shift(Q(1,2),Q(2),Q(1),k))
        outer = tuple(shifted(Q(1,2),Q(2),Q(1),s) for s in outer_shift)
        return ordinary_band(k),outer
    stack = [(left[0],right[0],0) for left,right in zip(ordinary_knots(),ordinary_knots()[1:])]
    count = 0
    while stack:
        a,b,depth = stack.pop()
        ia,oa = endpoints(a)
        ib,ob = endpoints(b)
        common_width = min(ia[1],ib[1])-max(ia[0],ib[0])
        if common_width>fraction*(ob[1]-oa[0]):
            count += 1
            continue
        assert depth<25, (a,b,fraction)
        middle = (a+b)/2
        stack.extend(((a,middle,depth+1),(middle,b,depth+1)))
    return count


def check_ordinary_sections():
    from planar_translation_vertices import inverse_shift
    from verify_envelope import shear_envelope
    for row in [
        ("7071/5000","1.39971231","1.40410299","1.39911143","1.40586023"),
        ("7131/5000","1.40949280","1.41439330","1.40671880","1.41680208"),
        ("359/250","1.41747923","1.42279839","1.41441218","1.42376171"),
        ("14377/10000","1.41887364","1.42425658","1.41597425","1.42483372")]:
        k,l,h,outer_l,outer_h = map(Q,row)
        attained = ordinary_band(k)
        x = inverse_shift(Q(1,2),Q(2),Q(1),k)
        low,high = (shifted(Q(1,2),Q(2),Q(1),s) for s in shear_envelope(x))
        assert outer_l<=low<=attained[0]<=l<h<=attained[1]<=high<=outer_h


if __name__ == "__main__":
    check_widths()
    check_ordinary_sections()
    print("Ordinary twofold coverage above 48.5 percent on",ordinary_coverage(Q(".485")),"intervals",flush=True)
    uniform_outer()
