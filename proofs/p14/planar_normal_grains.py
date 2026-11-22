"""Attained planar shear intervals from rotations of orthotropic sequential laminates."""

import csv
from fractions import Fraction as F
from functools import cache
from pathlib import Path

from angular_shear_sections import _excluded_translation, _polycrystal_ceiling, normal_moment_stiffness
from finite_staircase_sections import shifted


SECOND_MOMENTS = tuple(map(F,("1/2","1","3/4","7/16","9/16","5/8","7/8")))


def admissible_squared_means(matrix,core,q,K,h):
    """All W=(mean cos(2 theta))^2 at which the grain's bulk interval contains K."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    q,K,h = map(F,(q,K,h))
    if not (0<=h<=1 and 0<q<1 and min(k,m,l,n)>0):
        raise ValueError("Require positive moduli, a nontrivial matrix fraction and h in [0,1]")
    a = 1/(k+m)
    dk,dm = l-k,n-m
    d = 1+q*dm*(1/m-(1/m-a)*h)
    shear = m+(1-q)*dm/d
    e0,e1 = 1+q*dk*a,-q*q*dk*a*a*dm/d
    v1 = (q*a*dm/d)**2
    g = (1-q)*dk
    # Each pair gives the constant and linear coefficient of a nonpositive minor.
    reuss = (shear*((k-K)*e0+g),(k-K)*(shear*e1+g*v1))
    upper = ((K+shear)*((K-k)*e0-g),(K-k)*((K+shear)*e1+g*v1))
    lo,hi = F(0),h
    for constant,slope in (reuss,upper):
        if slope>0:
            hi = min(hi,-constant/slope)
        elif slope<0:
            lo = max(lo,-constant/slope)
        elif constant>0:
            return None
    return (lo,hi) if lo<=hi else None


def join_grain(grain,low,high):
    """Improve the two shear witnesses at a bulk contained in this grain's rectangle."""
    A,D,G,B2 = grain
    det = A*D-B2
    inverse = D/det,A/det,1/G,B2/det**2
    if _excluded_translation(low,grain,False):
        low = _polycrystal_ceiling(grain,low,False)
    if _excluded_translation(1/high,inverse,True):
        high = 1/_polycrystal_ceiling(inverse,1/high,True)
    return low,high


def contains_bulk(grain,K):
    A,D,_,B2 = grain
    return (A-K)*D<=B2 and (K-A)*(K+D)+B2<=0


def proposed_grain(row):
    """Move the rounded moments to the prescribed exact bulk if necessary."""
    a = F(row["k1"]),F(row["m1"])
    b = F(row["k2"]),F(row["m2"])
    f,t = F(row["fraction1"]),F(row["bulk_position"])
    left,right = (shifted(f,a[0],b[0],m) for m in (a[1],b[1]))
    K = left+(right-left)*t
    matrix,core,q = (a,b,f) if row["matrix_phase"]=="1" else (b,a,1-f)
    W = F(row["cos2_mean"])**2
    h = max(W,(1+F(row["cos4_mean"]))/2)
    interval = admissible_squared_means(matrix,core,q,K,h)
    if interval is None:
        raise ValueError("The proposed second moment cannot reach this bulk")
    W = max(interval[0],min(W,interval[1]))
    grain = normal_moment_stiffness(matrix,core,q,W,h)
    if not contains_bulk(grain,K):
        raise ArithmeticError("The grain fails its exact bulk test")
    return (a,b,f),K,grain


@cache
def stored_grains(a,b,f):
    """Certified boxes for the matching phase pair in units of its lower shear."""
    boxes = []
    with Path(__file__).with_name("planar_normal_witnesses.csv").open(newline="") as source:
        for row in csv.DictReader(source):
            if (F(row["k1"]),F(row["m1"]),F(row["k2"]),F(row["m2"]),F(row["fraction1"]))!=(*a,*b,f):
                continue
            _,_,grain = proposed_grain(row)
            boxes.append((grain,*join_grain(grain,b[1],a[1])))
    return tuple(boxes)


def include_normal_grains(phase1,phase2,f,K,band,second_moments):
    """Add grains with given h, in either matrix, to an attained interval at K."""
    a,b = tuple(map(F,phase1)),tuple(map(F,phase2))
    f,K = F(f),F(K)
    low,high = band
    for h in map(F,second_moments):
        for matrix,core,q in ((a,b,f),(b,a,1-f)):
            bounds = admissible_squared_means(matrix,core,q,K,h)
            if bounds is None:
                continue
            left,right = bounds
            for W in dict.fromkeys((left,right,(left+right)/2)):
                grain = normal_moment_stiffness(matrix,core,q,W,h)
                low,high = join_grain(grain,low,high)
    return low,high


def normal_grain_section(phase1,phase2,f,K,band):
    """Use stored rectangles throughout their bulk range and construct new ones at K."""
    a,b = tuple(map(F,phase1)),tuple(map(F,phase2))
    f,K = F(f),F(K)
    if a[1]>b[1]:
        a,b,f = b,a,1-f
    unit = a[1]
    low,high = band
    for grain,least,greatest in stored_grains(tuple(k/unit for k in a),tuple(k/unit for k in b),f):
        if contains_bulk(grain,K/unit):
            low,high = min(low,unit*least),max(high,unit*greatest)
    low,high = include_normal_grains(a,b,f,K,(low,high),SECOND_MOMENTS)
    for matrix,core,q in ((a,b,f),(b,a,1-f)):
        low,high = coated_harmonic_section(matrix,core,q,K,(low,high))
    return low,high


def coated_harmonic_bulk(matrix,core,q,g,W):
    """Coat a Reuss-bulk two-normal polycrystal with more of its matrix phase."""
    k,m = matrix
    l,n = core
    inner = shifted(g,k,l,shifted(g*W,n,m,0))
    return shifted((1-q)/(1-g),inner,k,m)


def coated_harmonic_section(matrix,core,q,K,band):
    """Two-normal fine grain with variable local fraction and an isotropic final coat."""
    k,m = matrix
    l,n = core
    low,high = band
    soft,hard = sorted((m,n))
    for W in map(F,("9/20","1/2","3/5")):
        left,right = F(0),q
        Kleft,Kright = (coated_harmonic_bulk(matrix,core,q,g,W) for g in (left,right))
        if not min(Kleft,Kright)<=K<=max(Kleft,Kright):
            continue
        for _ in range(28):
            mid = (left+right)/2
            Kmid = coated_harmonic_bulk(matrix,core,q,mid,W)
            if (K<=Kmid)==(Kleft<=Kright):
                right,Kright = mid,Kmid
            else:
                left,Kleft = mid,Kmid
        witnesses = []
        for g in (left,right):
            p = (1-q)/(1-g)
            grain = normal_moment_stiffness(matrix,core,g,W,W)
            cell_low,cell_high = join_grain(grain,hard,soft)
            shift = k*m/(k+2*m)
            witnesses.append((shifted(p,cell_low,m,shift),shifted(p,cell_high,m,shift)))
        # Mix the two materials across the exact prescribed bulk. Their common
        # lower or upper shear estimate persists all the way between the bulks.
        low = min(low,max(a for a,_ in witnesses))
        high = max(high,min(b for _,b in witnesses))
    return low,high
