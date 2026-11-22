"""Certify an isotropic coating of spatial grains with two reflected normal laws."""

import csv
from fractions import Fraction as F
from functools import cache
from pathlib import Path

import sympy as sp

from attainable import AXES, GRAM, IDENTITY, layer, rotate
from finite_staircase_sections import at_bulk, edge, shear_shift, shifted
from spatial_grain_shear import isotropic_shear_witness, uniform_bulk_grain


def normal_moments(h,s,ring):
    """Second and fourth Cartesian moments for a reflected point or a uniform ring."""
    if ring:
        v = (1-h)/2
        return sp.Matrix([v,v,h]),sp.Matrix([
            [3*v*v/2,v*v/2,h*v], [v*v/2,3*v*v/2,h*v], [h*v,h*v,h*h]])
    a = sp.Matrix([(1-h)*s,(1-h)*(1-s),h])
    return a,a*a.T


def raw_grain(matrix,core,fraction,ring,h1,s1,h2,s2,mass):
    q,h1,s1,h2,s2,mass = map(sp.Rational,(fraction,h1,s1,h2,s2,mass))
    a1,b1 = normal_moments(h1,s1,ring)
    a2,b2 = normal_moments(h2,s2,ring)
    A,B = mass*a1+(1-mass)*a2,mass*b1+(1-mass)*b2
    return moment_stiffness(matrix,core,q,A,B)


def moment_stiffness(matrix,core,q,A,B):
    k,m = map(sp.Rational,matrix)
    l,n = map(sp.Rational,core)
    factor = 1/(k+4*m/3)-1/m
    green = sp.zeros(6)
    green[:3,:3] = sp.diag(*A)/m+factor*B
    for s,(i,j) in enumerate(((0,1),(0,2),(1,2)),start=3):
        green[s,s] = (A[i]+A[j])/(4*m)+factor*B[i,j]
    hydro = IDENTITY*IDENTITY.T
    dev = GRAM-hydro/3
    base = k*hydro+2*m*dev
    delta = (l-k)*hydro+2*(n-m)*dev
    return base+(1-q)*(sp.eye(6)+q*delta*green).inv()*delta


@cache
def grain_trials(matrix,core,reuss,ring,h1,s1,h2,s2,mass):
    raw = raw_grain(matrix,core,F(1,2),ring,h1,s1,h2,s2,mass)
    return orthotropic_trials(raw,reuss,matrix,core)


def orthotropic_trials(raw,reuss,matrix,core):
    bulk = (1/(IDENTITY.T*raw.inv()*IDENTITY)[0] if reuss
            else (IDENTITY.T*raw*IDENTITY)[0]/9)
    swap = sp.Matrix([[0,1,0],[1,0,0],[0,0,-1]])
    x,y,z = AXES
    axial = layer(raw,rotate(raw,swap),sp.S.Half,x+y if reuss else z)
    grain = uniform_bulk_grain(axial,reuss,y_rotation=-1)
    assert grain*IDENTITY==3*bulk*IDENTITY
    # Round the deviatoric block before further laminations, retaining an exact
    # Loewner enclosure and exactly the same hydrostatic eigenvalue.
    proj = sp.eye(6)-IDENTITY*IDENTITY.T/3
    base = bulk*IDENTITY*IDENTITY.T
    # Each constituent bounds the Kelvin energy below by phase_floor.
    # Keep the lower rounded tensor positive even for very small moduli.
    k,m = map(F,matrix)
    l,n = map(F,core)
    phase_floor = min(3*k,2*m,3*l,2*n)
    unit = max(10**10,-(-32//phase_floor))
    approx = (grain-base).applyfunc(lambda v: sp.floor(v*unit+sp.S.Half)/unit)
    center = base+proj*approx*proj
    radius = sp.Rational(3,unit)*proj
    lower = isotropic_shear_witness(center-radius,bulk,3)[0]
    upper = isotropic_shear_witness(center+radius,bulk,3)[1]
    return F(bulk),F(lower*unit//1,unit),F(-(-upper*unit//1),unit)


def mixture_trial(K,core,coat,upper):
    """One-sided guaranteed shear at exact K, accounting for both uncertain input shears."""
    ka,la,ha = core
    kb,lb,hb = coat
    if not min(ka,kb)<=K<=max(ka,kb) or ka==kb:
        raise ValueError("The two grain bulks must bracket the prescribed bulk")
    ma,mb = (la,lb) if upper else (ha,hb)
    # The fraction of core is monotone in the shift 4*m_coat/3.
    def fraction(m):
        shift = 4*m/3
        return (K-kb)*(ka+shift)/((ka-kb)*(K+shift))
    values = [shifted(fraction(s),ma,mb,shear_shift(3,kb,mb)) for s in (lb,hb)]
    return (min if upper else max)(values)


def phases(c,opposed):
    return ((c,1),(1,c)) if opposed else ((1,1),(c,c))


@cache
def proposed_pairs():
    proposals = {}
    with Path(__file__).with_name("spatial_grain_pairs.csv").open() as source:
        for row in csv.DictReader(source):
            c = int(row["contrast"])
            opposed = row["ordering"]=="opposed"
            soft,hard = phases(c,opposed)
            matrix,core = (hard,soft) if row["matrix"]=="high" else (soft,hard)
            key = (c,opposed,F(row["bulk_position"]),row["side"]=="upper")
            args = matrix,core,row["loading"]=="stress",row["law"]=="ring"
            moments = tuple(F(row[k]) for k in ("axial1","azimuth1","axial2","azimuth2","mass"))
            proposals.setdefault(key,{})[row["role"]] = (*args,*moments)
    return proposals


def certified_pair(c,opposed,t,upper):
    a,b = phases(c,opposed)
    left,right = (shifted(F(1,2),F(a[0]),F(b[0]),F(4*m,3)) for m in (1,c))
    K = left+(right-left)*t
    pair = proposed_pairs()[c,opposed,t,upper]
    return mixture_trial(K,grain_trials(*pair["core"]),grain_trials(*pair["coat"]),upper)


def axis_bulk(matrix,core,q,weights,reuss):
    """Exact hydrostatic bulk of a grain coated along three coordinate axes."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    q = F(q)
    p,b,c = map(F,weights)
    r2 = (3*(p*p+b*b+c*c)-1)/2
    cubic = (27*p*b*c-1+3*r2)/2
    a = 1/(k+4*m/3)
    d = q*(n-m)
    alpha = 3*(1-k*a)/2
    H = n if reuss else m+d
    coefficient = d*alpha/3
    D = H-d+coefficient
    corrected = a-F(4,3)*m*a*a*d*(D*r2-coefficient*cubic)/(D*D-coefficient**2*r2)
    return k+(1-q)*(l-k)/(1+q*(l-k)*corrected)


@cache
def axis_trials(matrix,core,q,weights,reuss):
    A = sp.Matrix([sp.Rational(v) for v in weights])
    raw = moment_stiffness(matrix,core,sp.Rational(q),A,sp.diag(*A))
    record = orthotropic_trials(raw,reuss,matrix,core)
    assert record[0]==axis_bulk(matrix,core,q,weights,reuss)
    return record


def axis_band(a,b,f,K,band,*,precision=13):
    """Interpolate perpendicular-normal grains at an exact prescribed bulk."""
    lo,hi = band
    for matrix,core,q in ((a,b,f),(b,a,1-f)):
        for reuss in (False,True):
            for two in (True,False):
                def weights(v):
                    return (v,1-v,F(0)) if two else (v,v,1-2*v)
                left,right = (F(1,2),F(1)) if two else (F(1,3),F(1,2))
                kl,kr = (axis_bulk(matrix,core,q,weights(v),reuss) for v in (left,right))
                if kl==kr or not min(kl,kr)<=K<=max(kl,kr):
                    continue
                if K==kl:
                    right=left
                elif K==kr:
                    left=right
                else:
                    for _ in range(precision):
                        mid = (left+right)/2
                        km = axis_bulk(matrix,core,q,weights(mid),reuss)
                        if km==K:
                            left=right=mid
                            break
                        if (K<km)==(kl<kr):
                            right=mid
                        else:
                            left=mid
                # Choose which eigenaxis is kept as the third axis in the first layer.
                for j in range(3 if two else 2):
                    records = []
                    for v in dict.fromkeys((left,right)):
                        w = weights(v)
                        records.append(axis_trials(matrix,core,q,w[j:]+w[:j],reuss))
                    if len(records)==1:
                        _,low,high = records[0]
                        lo,hi = min(lo,high),max(hi,low)
                    else:
                        for one,other in (records,records[::-1]):
                            lo = min(lo,mixture_trial(K,one,other,False))
                            hi = max(hi,mixture_trial(K,one,other,True))
    return lo,hi


@cache
def section_vertices(c,opposed,soft_fraction):
    rows = []
    soft,hard = phases(c,opposed)
    left,right = (shifted(soft_fraction,F(soft[0]),F(hard[0]),F(4*m,3)) for m in (1,c))
    with Path(__file__).with_name("spatial_grain_verified_sections.csv").open() as source:
        for row in csv.DictReader(source):
            if (int(row["contrast"])==c and (row["ordering"]=="opposed")==opposed
                    and F(row["soft_fraction"])==soft_fraction):
                K = left+(right-left)*F(row["bulk_position"])
                lower,upper=F(row["shear_lower"]),F(row["shear_upper"])
                if K==left or K==right:
                    recipe=(soft,hard,1-soft_fraction) if K==left else (hard,soft,soft_fraction)
                    _,el,eh=edge(3,*recipe)
                    lower,upper=min(lower,el),max(upper,eh)
                rows.append((K,lower,upper))
    return rows


def interpolate_vertices(rows,K):
    """Closed interval obtained by joining certified isotropic endpoint materials."""
    from bisect import bisect_left
    index = bisect_left(rows,(K,))
    if index<len(rows) and rows[index][0]==K:
        return rows[index][1:]
    if not 0<index<len(rows):
        raise ValueError("Bulk is outside the stored range")
    A,B = rows[index-1:index+1]
    lo = min(at_bulk(3,(m[0],m[1]),(n[0],n[1]),K) for m,n in ((A,B),(B,A)))
    hi = max(at_bulk(3,(m[0],m[2]),(n[0],n[2]),K) for m,n in ((A,B),(B,A)))
    return lo,hi


def orthotropic_section(a,b,f,K,band):
    """Include certified two-law grains and the perpendicular-normal family at this bulk."""
    low,high = sorted((a,b),key=lambda material:material[1])
    unit = low[1]
    ratio = high[1]/unit
    soft_fraction = f if low==a else 1-f
    normalized = tuple(tuple(v/unit for v in phase) for phase in (low,high))
    if ratio in (2,10):
        for opposed in (False,True):
            if normalized==phases(ratio,opposed):
                rows = section_vertices(ratio,opposed,soft_fraction)
                if rows:
                    lower,upper = interpolate_vertices(rows,K/unit)
                    band = min(band[0],unit*lower),max(band[1],unit*upper)
                    if any(K==unit*v[0] for v in rows):
                        return band
    result = axis_band(*normalized,soft_fraction,K/unit,tuple(v/unit for v in band))
    return tuple(unit*v for v in result)
