"""Sharp angular regions for arbitrary matrix coatings and finite spatial class tests."""

from fractions import Fraction as F

from angular_shear_sections import path_maximum, statistic_range
from finite_staircase_sections import shifted
from planar_translation_vertices import inverse_shift


def coating_fourth_range(dimension, matrix_fraction, amplitude):
    """Return the attained fourth-statistic interval at x = matrix_fraction * amplitude**2.

    The designated phase is the surviving core. The coating can use any normal law.
    """
    p, s = map(F,(matrix_fraction,amplitude))
    if not 0 < p < 1 or not 0 <= s <= 1:
        raise ValueError("Require an interior phase fraction and an amplitude in [0,1]")
    if dimension == 3:
        floor = (35*s*s-10*s-7)/18
        high = (7+5*s*s)/12
    elif dimension == 2:
        floor = 2*s*s-1
        high = F(1)
    else:
        raise ValueError("Use dimension two or three")
    return p*max(F(0),floor)**2, p*high


def stratified_shear_band(matrix, core, bulk, *, equal_fraction_grains=False):
    """Necessary half-volume 3D shear interval in a class of coated strata.

    Each coarse layering can use arbitrary local concentrations, coating matrices and
    normals. Set equal_fraction_grains=True for assemblies of unstratified
    half-volume grains. In both cases the higher-shear phase is passed as core.
    """
    matrix, core = tuple(map(F,matrix)), tuple(map(F,core))
    k,m = matrix
    l,n = core
    bulk = F(bulk)
    if min(k,m,l,n)<=0 or m>=n or k==l:
        raise ValueError("Require positive phases, distinct bulks and higher shear in the second phase")
    f = F(1,2)
    ks = [shifted(f,l,k,4*q/3) for q in (m,n)]
    if not ks[0]<=bulk<=ks[1]:
        raise ValueError("Bulk outside the physical interval")
    u = (3*inverse_shift(f,l,k,bulk)/4-m)/(n-m)
    left,right = statistic_range(3,matrix,core,u)
    slope, offset = (F(9,10),F(17,80)) if equal_fraction_grains else (F(1,25),F(8,625))
    # Clip the support to the unit square before evaluating material moduli.
    lower = ((F(0),F(0)),(offset/slope,F(0)),(F(1),slope-offset))
    upper = tuple((1-x,1-z) for x,z in reversed(lower))
    phases = (matrix,core)
    least = 1/path_maximum(3,phases,lower,left,right,True)
    greatest = path_maximum(3,phases,upper,left,right,False)
    return shifted(f,n,m,least), shifted(f,n,m,greatest)
