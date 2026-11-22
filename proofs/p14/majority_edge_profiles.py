"""Fraction transfer for certified planar honeycombs and spatial lattice duals."""
from bisect import bisect_left
from fractions import Fraction as Q
from functools import lru_cache

from finite_staircase_sections import log_lower


# The fitted continuum mesh has 36 subdivisions on each polygon edge.
HONEYCOMBS = tuple((Q(j,100), Q(v,100000)) for j,v in enumerate((
    76229,74867,73400,71820,70116,68274,66282,64124,61782,59235,
    56457,53418,50079,46392,42289,37677,32418,26285,18880,9524),80))
# The 96-subdivision continuum trials improve the last two planar seeds.
REFINED_HONEYCOMBS = {Q(49,50):Q('.20454'), Q(99,100):Q('.11584')}
# The physical displacement trials at these fractions also certify the fourth
# statistic, by inverting the lower shear inequality in PLANAR-NESTED-EDGE.md.
ELASTIC_HONEYCOMBS = {Q(7,8):Q('.6260537'), Q(9,10):Q('.5655767'),
                      Q(181,200):Q('.5493613'), Q(363,400):Q('.5426927'),
                      Q(909,1000):Q('.5382658'), Q(91,100):Q('.5352855'),
                      Q(19,20):Q('.3792350')}
PLANAR_SEEDS = tuple(sorted({
    **dict(HONEYCOMBS), **REFINED_HONEYCOMBS, **ELASTIC_HONEYCOMBS,
}.items()))
SPATIAL_DUALS = ((Q(7,10),Q('.60684')), (Q(4,5),Q('.53236')), (Q(9,10),Q('.39055')))
A15_DUALS = ((Q(7,10),Q('.61092')), (Q(4,5),Q('.53985')),
             (Q(9,10),Q('.397433')), (Q(19,20),Q('.263478')))
C15_DUALS = ((Q(1,2),Q('.69434924')), (Q(7,10),Q('.63370298')),
             (Q(4,5),Q('.55921638')), (Q(9,10),Q('.40901804')),
             (Q(37,40),Q('.35096676')), (Q(47,50),Q('.30712772')),
             (Q(19,20),Q('.27543647')), (Q(24,25),Q('.23782561')))
C15_POWER_DUALS = ((Q(1,2),Q('.69916358')),)
# Lower bounds on b*(z_b-Z_layer(b))/(1-b)^2 for three certified seeds.
# The logarithm enclosures in verify_spatial_power_cells.py check these constants.
CONTINUED_DUALS = ((Q(1,2),Q('.08678')), (Q(7,10),Q('.65277')), (Q(4,5),Q('2.06324')))


def transfer(dimension, f, g, z):
    """Isotropic matrix coating below the seed fraction, truncated stopping tree above it."""
    if f == g:
        return z
    p = 1-f
    axial = Q(1) if dimension == 2 else Q(7,12)
    if f < g:
        return ((1-g)*z+axial*(g-f)**2)/p
    if dimension == 2:
        return p/f*(g*z/(1-g)-(f-g)+2*log_lower((1-g)/p))
    # Bound the stopping-core conditional fourth energy from below by its value at f.
    return p*p/f*(g*z/(1-g)**2+axial*p*p*(f/p**3-g/(1-g)**3))


@lru_cache(maxsize=4096)
def majority_statistic(dimension, f):
    if dimension == 3:
        best = max(transfer(3,f,g,z) for g,z in A15_DUALS+C15_DUALS+C15_POWER_DUALS)
        if Q(1,2)<=f<1:
            p=1-f
            layer=p*(-Q(7,6)+Q(35,24)*log_lower(Q(3,2))
                     +7*(13+2*f)/(72*f)*log_lower(1/p))
            coefficient=max(c for b,c in CONTINUED_DUALS if b<=f)
            best=max(best,layer+coefficient*p**2/f)
        return max(best,spatial_continuation(f)) if f >= SPATIAL_DUALS[0][0] else best
    # Include the original neighbours when a newly certified seed splits their interval.
    i = bisect_left(HONEYCOMBS,(f,Q(0)))
    j = bisect_left(PLANAR_SEEDS,(f,Q(0)))
    original = ((g,max(z,REFINED_HONEYCOMBS.get(g,0))) for g,z in HONEYCOMBS[max(0,i-1):i+1])
    return max(transfer(2,f,g,z) for g,z in (*original,*PLANAR_SEEDS[max(0,j-1):j+1]))



def stopping_mass(x):
    return x/(1-x)**3


@lru_cache(maxsize=1)
def spatial_prefixes():
    """Normalized lower energies at spatial grid knots and stopping energies within each bin."""
    seeds = dict(A15_DUALS+C15_DUALS)
    start = Q(7,10)
    values = [start*seeds[start]/(1-start)**2]
    energies = []
    unit = 10**12
    for j in range(1401,1981):
        left,right = Q(j-1,2000),Q(j,2000)
        h = (1+2*right)/3
        energy = (7*(1-right)/12)**2+Q(35,64)*(1-h)*majority_statistic(2,h)
        energy = Q(int(energy*unit),unit)
        gain = (stopping_mass(right)-stopping_mass(left))*energy
        value = values[-1]+Q(int(gain*unit),unit)
        if right in seeds:
            value = max(value,right*seeds[right]/(1-right)**2)
        values.append(value)
        energies.append(energy)
    return values,energies


def spatial_continuation(f):
    values,energies = spatial_prefixes()
    last = Q(99,100)
    if f >= last:
        p, p0 = 1-f, 1-last
        seed = p0**2/last*values[-1]
        plain = transfer(3,f,last,seed)
        # Continue the planar 99% seed by its exact coordinate-stopping contribution.
        # In the spatial integral bound 3-2y from below at y=p0.
        g = HONEYCOMBS[-1][0]
        z = REFINED_HONEYCOMBS[g]
        d0 = Q(49,144)+Q(35,144)*(g*z/(1-g)-(1-g)+2*log_lower(3*(1-g)/(2*p0)))
        integral = d0*(1/p-1/p0)+Q(35,72)*((log_lower(p0/p)-1)/p+1/p0)
        return max(plain,p*p/f*(values[-1]+(3-2*p0)*integral))
    j = int(f*2000)
    left = Q(j,2000)
    current = values[j-1400]
    current += (stopping_mass(f)-stopping_mass(left))*energies[j-1400]
    return (1-f)**2/f*current
