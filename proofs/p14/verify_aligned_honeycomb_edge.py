"""Rational angular-energy enclosures for a honeycomb with direction-dependent triangle fillings."""

from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

import numpy as np

from finite_staircase_sections import attained_statistic, elastic, gaussian_sums, log_lower, moment_data, shear_shift, shifted
from verify_honeycomb_fourth_field import certificate, upper_sqrt
from verify_planar_coated_edge import Z_HALF, coated_core_moment
from majority_edge_profiles import C15_POWER_DUALS, majority_statistic


def tile_moments(t, b):
    """Opposite matrix mean times its mass, and unshifted matrix energy upper bound."""
    p = 1-t
    z = (1-b)*(2*log_lower(1/(1-b))-b)/b if b else 1
    mean = p*(t-b)/(1-b)
    energy = (p*(t-b)*t*t+p*p*((t-b)**2+b*(1-z)))/(1-b)
    return mean, energy


def aligned_enclosure(f, t, n, steps=12):
    p, coarse = 1-t,(f-t)/(1-t)
    assert 0 < t < f < 1
    tile = [tile_moments(t,t*j/steps) for j in range(steps+1)]
    offsets = [mass/p**2 for mass,_ in tile]
    unit = 2**16
    common = lcm(*(a.denominator for a in offsets))
    offset_num = np.array([int(a*common) for a in offsets],dtype=object)
    remainder = Q(0)
    slack = Q(0)

    def choose_triangle(real, imag, div, area):
        nonlocal remainder,slack
        re, im = np.asarray(real/div,dtype=float),np.asarray(imag/div,dtype=float)
        radius = np.sqrt(re*re+3*im*im)
        # Floating-point proposals select legal discrete fractions and rotation mixtures.
        choice = np.rint(np.maximum(0,1-float(p/t)*radius)*steps).astype(int)
        assert choice.min() >= 0 and choice.max() <= steps
        r = np.trunc(unit*re/np.maximum(radius,1e-30)).astype(np.int64)
        i = np.trunc(unit*im/np.maximum(radius,1e-30)).astype(np.int64)
        squared = r*r+3*i*i
        assert squared.max() <= unit**2
        for j,(mass,energy) in enumerate(tile):
            selected = choice == j
            remainder += area*(int(selected.sum())*energy
                               -mass**2*int(squared[selected].sum())/(p*unit**2))
            b = t*j/steps
            if b:
                log_high = sum(b**k/k for k in range(1,17))+b**17/(17*(1-b))
                # Difference between upper and lower tile energies from the logarithm.
                slack += area*int(selected.sum())*2*p*p*(log_high-log_lower(1/(1-b)))
        return offset_num[choice]*r,offset_num[choice]*i,unit*common

    trial,error,adjoint,cross = certificate(coarse,n,(1+t)/p,choose_triangle)
    dual = trial-2*cross+2*upper_sqrt(error*adjoint)+error
    direct = (upper_sqrt(trial)+upper_sqrt(error))**2
    lower = max(0,trial-2*cross-2*upper_sqrt(error*adjoint))
    return (1-(p**3*min(dual,direct)+remainder)/(f*(1-f)),
            1-(p**3*lower+remainder-slack)/(f*(1-f)))


def aligned_edge(f,t,n):
    return aligned_enclosure(f,t,n)[0]


def plain_enclosure(f,n):
    trial,error,adjoint,cross = certificate(f,n)
    shift = 2*upper_sqrt(error*adjoint)
    low = trial-2*cross-shift
    high = trial-2*cross+shift+error
    return 1-high/(f*(1-f)),1-low/(f*(1-f))


LAYER_NUMERATORS = (
    9715,9703,9691,9678,9665,9652,9638,9624,9609,9594,
    9578,9562,9546,9529,9511,9493,9474,9454,9434,9413,
    9392,9369,9346,9322,9297,9272,9241,9213,9185,9155,
    9124,9092,9058,9024,8987,8949,8909,8868,8824,8779,
)

# The triangle filling has fraction 1/15 in each of these conforming certificates.
ALIGNED_FRACTION_TRIALS = {
    Q(1,4):(96,Q('.9833741')), Q('.26'):(40,Q('.981989')), Q('.265'):(48,Q('.9815264')),
    Q('.27'):(48,Q('.9809619')), Q('.275'):(48,Q('.9803885')), Q('.28'):(40,Q('.979715')),
    Q('.285'):(48,Q('.9792164')), Q('.29'):(48,Q('.9786177')), Q('.295'):(48,Q('.9780082')),
    Q('.330'):(40,Q('.973382')), Q('.336'):(40,Q('.972554')),
}


@lru_cache(maxsize=None)
def spatial_from_tiles(f,coated=True,all_fractions=True):
    result = Q(0)
    def core_mass(x):
        return (1-f)**3*x/(1-x)**3
    for j,numerator in enumerate(LAYER_NUMERATORS,41):
        g = Q(j,120)
        for i in range(1,33):
            end = (3*(g-Q(32-i,32*120))-1)/2
            left = end-Q(3,2*32*120)
            if left >= f:
                return result/(f*(1-f))
            x = min(f,end)
            h = (1+2*x)/3
            mass = core_mass(x)-core_mass(left)
            transverse = (1-g)*Q(numerator,10000)+(g-h)**2
            if coated:
                transverse = max(transverse,coated_core_moment(h,all_fractions))
            value = (7*(1-x)/12)**2+Q(35,64)*transverse
            result += mass*value
    if f > Q(1,2):
        left = Q(1,2)
        if coated and all_fractions:
            seed = dict(C15_POWER_DUALS)[left]
            result = max(result,(1-f)**3*left*seed/(1-left)**2)
        for j in range(501, 1001):
            x = min(f,Q(j,1000))
            h = (1+2*x)/3
            transverse = (1-h)**2
            if coated:
                transverse = max(transverse,coated_core_moment(h,all_fractions))
                if all_fractions:
                    transverse = max(transverse,(1-h)*majority_statistic(2,h))
            value = (7*(1-x)/12)**2+Q(35,64)*transverse
            increment = (core_mass(x)-core_mass(left))*value
            result += Q(int(increment*10**15),10**15)
            if x == f:
                break
            left = x
    return result/(f*(1-f))


@lru_cache(maxsize=None)
def attained_with_tiles(dimension,f):
    original = attained_statistic(dimension,f)
    if dimension == 3:
        layer = Q(int(spatial_from_tiles(f)*10**8),10**8)
        return max(original,layer,majority_statistic(3,f))
    data = [(Q(j,120),Q(z,10000)) for j,z in enumerate(LAYER_NUMERATORS,41)]
    data += [(g,z) for g,(_,z) in ALIGNED_FRACTION_TRIALS.items()]
    data += [(Q(1,2),Q(".947243")),(Q(1,3),Q(".973")),(Q(31,100),Q(".974959")),
             (Q(3,10),Q(".97743")),(Q(1,5),Q(".98801"))]
    # Increase every terminal core density of the branched half-area cell affinely.
    raised = Q(".947243")*(1-f)/f if f>=Q(1,2) else 0
    return max([original,raised,majority_statistic(2,f),coated_core_moment(f)/(1-f)]+
               [((1-g)*z+(g-f)**2)/(1-f) for g,z in data if g>=f])


def half_edge(dimension, matrix, core, z):
    k,m = map(Q,matrix)
    l,n = map(Q,core)
    f = Q(1,2)
    bulk = shifted(f,l,k,Q(2*(dimension-1),dimension)*m)
    base = shifted(f,n,m,shear_shift(dimension,k,m))
    data = moment_data(k,m,f,z,dimension)
    low,high = sorted(elastic(m,n,f,*data[:2],s) for s in gaussian_sums(*data))
    return bulk,base,low,high


def verify_sections():
    new = Q(".941777")
    plain = Q(".937641")
    assert (1-plain) > (1-new)*Q(107,100)
    assert spatial_from_tiles(Q(1,2),False) > Q(".68695382")
    assert spatial_from_tiles(Q(1,2),True,False) > Q(".68765089")
    assert spatial_from_tiles(Q(1,2)) > Q(".69019")
    assert (1-plain) > (1-Z_HALF)*Q(116,100)
    assert (1-Q(".942128")) > (1-Z_HALF)*Q(108,100)
    # All half-fraction hierarchical laminates on either exact edge have
    # fourth statistic <= sqrt(2)-1/2. The larger rational ceiling suffices.
    from finite_staircase_sections import PLANAR_COATED_TRIALS
    laminate = Q(".914214")
    assert (laminate+Q(1,2))**2 > 2
    assert half_edge(2,(1,1),(2,2),laminate)[3] < Q(54727,40000) < PLANAR_COATED_TRIALS[1,1,2,2]
    assert half_edge(2,(2,2),(1,1),laminate)[2] > Q(2751,2000) > PLANAR_COATED_TRIALS[2,2,1,1]
    for dimension,a,b,bulks,shears,z,previous in [
        (2,(1,1),("116/113","17/16"),("461/455","845/834"),
         ("1.0305376227","1.0305376246"),new,plain),
        (3,(8,1),(2,2),("68/19","88/23"),("1.421644","1.422140"),Q(".68695"),Q(".6656")),
        (3,(500,1),(625,"5/4"),("1879500/3383","376125/677"),
         ("1.11942120","1.11942440"),Q(".68695"),Q(".6656")),
        (2,(1,1),("36/35","16/15"),("143/141","2216/2185"),
         ("1.0325242911","1.0325242947"),Z_HALF,Q(".942128")),
        (3,(8,1),(2,2),("68/19","88/23"),("1.421638","1.422153"),Q(".68765089"),Q(".6656")),
        (3,(500,1),(625,"5/4"),("1879500/3383","376125/677"),
         ("1.11942080","1.11942482"),Q(".68765089"),Q(".6656")),
        (3,(8,1),(2,2),("68/19","88/23"),("1.421615","1.422200"),Q(".69019"),Q(".6656")),
        (3,(500,1),(625,"5/4"),("1879500/3383","376125/677"),
         ("1.11941936","1.11942636"),Q(".69019"),Q(".6656")),
    ]:
        left,low_base,witness_lo,_ = half_edge(dimension,a,b,z)
        right,high_base,_,witness_hi = half_edge(dimension,b,a,z)
        lower,upper = map(Q,shears)
        assert (left,right) == tuple(map(Q,bulks))
        assert low_base < lower < upper < witness_lo and witness_hi < lower < upper < high_base
        if dimension == 2:
            assert half_edge(2,a,b,previous)[3] < lower
            assert half_edge(2,b,a,previous)[2] > upper
        else:
            assert half_edge(3,a,b,previous)[2] < half_edge(3,b,a,previous)[3]


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--layer-table"]:
        for j,numerator in enumerate(LAYER_NUMERATORS,41):
            t = Q(1,16) if j <= 66 else Q(1,25)
            assert aligned_edge(Q(j,120),t,32) >= Q(numerator,10000)
        print("Verified forty transverse textures and spatial lower bound",float(spatial_from_tiles(Q(1,2))))
    elif len(sys.argv) == 4:
        f,t = map(Q,sys.argv[1:3])
        mesh = int(sys.argv[3])
        print(float(aligned_edge(f,t,mesh)) if t else list(map(float,plain_enclosure(f,mesh))))
    elif sys.argv[1:] == ["--sections"]:
        verify_sections()
        print("Verified exact physical bulk sections and the two planar separations.")
    else:
        lo,hi = aligned_enclosure(Q(1,2),Q(1,16),64)
        assert Q(".941777") < lo <= hi < Q(".942128")
        assert aligned_edge(Q(3,10),Q(3,50),64) > Q(97743,10**5)
        assert aligned_edge(Q(1,5),Q(1,20),64) > Q(98801,10**5)
        lower,upper = plain_enclosure(Q(1,2),64)
        assert Q(".937235") < lower <= upper < Q(".937641")
        verify_sections()
        print("Verified planar edge improvements, finite sections and spatial lower bound",
              float(spatial_from_tiles(Q(1,2))))
