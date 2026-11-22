"""Spatial shear witnesses at the exact limiting bulk of a cone-coated grain."""

from fractions import Fraction
from functools import cache
from math import isqrt

import sympy as sp

from attainable import AXES, IDENTITY, coordinates, layer, rotate, rotation, shear_trials
from verify_bounds import TENSORS


def ring_stiffness(matrix, core, q, r, four_spokes=False, triangle_normal=None):
    """Cartesian cone grain, optionally a laminate of two opposite three-spoke cones."""
    k,m = map(sp.Rational,matrix)
    l,n = map(sp.Rational,core)
    q,r = map(sp.Rational,(q,r))
    h = (1+2*r)/3
    a = 1/(k+4*m/3)
    eta = k*a
    projection = eta*r**2+(1-r)**2/3
    G = sp.diag(a/3,(1-projection)/(2*m),0,0,0,0)
    G[0,1] = G[1,0] = sp.sqrt(2)*a*r/3
    equator = (1-h)/(2*m)
    angular = (a-1/m)*(1-h)**2/4
    G[2,2] = equator + (2 if four_spokes else 1)*angular
    G[3,3] = equator + (0 if four_spokes else 1)*angular
    G[4,4] = G[5,5] = (1+h)/(4*m)+(a-1/m)*h*(1-h)
    C = sp.diag(3*k,*[2*m]*5)
    delta = sp.diag(3*(l-k),*[2*(n-m)]*5)
    fine = C+(1-q)*(sp.eye(6)+q*delta*G).inv()*delta
    basis = [sp.eye(3)/sp.sqrt(3),sp.diag(-1,-1,2)/sp.sqrt(6),
             sp.diag(1,-1,0)/sp.sqrt(2)]
    for i,j in ((0,1),(0,2),(1,2)):
        unit = sp.zeros(3)
        unit[i,j] = unit[j,i] = 1/sp.sqrt(2)
        basis.append(unit)
    change = sp.Matrix([[(E*F).trace() for F in TENSORS[:6]] for E in basis])
    if triangle_normal is None:
        return change.T*fine*change
    if four_spokes:
        raise ValueError("Select one azimuth law for the cone")
    # Equatorial and axial shear modes couple in opposite signs on the two triangles.
    delta_s = 2*(n-m)
    u,v = 1+q*delta_s*G[2,2],1+q*delta_s*G[4,4]
    t2 = (q*delta_s*(a-1/m))**2*h*(1-h)**3/4
    det = u*v-t2
    fine[2,2] = fine[3,3] = 2*m+(1-q)*delta_s*v/det
    fine[4,4] = fine[5,5] = 2*m+(1-q)*delta_s*u/det
    amplitude2 = ((1-q)*delta_s/det)**2*t2
    mean = change.T*fine*change
    sign = sp.zeros(6)
    sign[2,4] = sign[4,2] = 1
    sign[3,5] = sign[5,3] = -1
    normal = sp.Matrix(triangle_normal)
    jumps = sp.Matrix.hstack(*(coordinates((e*normal.T+normal*e.T)/2) for e in AXES))
    traction = change.T*sign*change*jumps
    acoustic = jumps.T*mean*jumps
    return mean-amplitude2*traction*acoustic.inv()*traction.T


def uniform_bulk_grain(fine, reuss, axial_weights=(sp.Rational(1,3),)*3, y_rotation=1):
    """Keep uniform hydrostatic stress or strain while averaging an axial hydrostatic response."""
    wx,wy,wz = map(sp.Rational,axial_weights)
    if min(wx,wy,wz)<0 or wx+wy+wz!=1:
        raise ValueError("Need three nonnegative weights of unit sum")
    x,y,z = AXES
    cx = rotate(fine,rotation(1,0,1))
    cy = rotate(fine,rotation(0,0,y_rotation))
    if wz==1:
        return fine
    A = layer(cx,fine,1-wz,x+z if reuss else y)
    B = layer(cy,fine,1-wz,y+z if reuss else x)
    return layer(A,B,wx/(1-wz),x+y if reuss else z)


def isotropic_shear_witness(grain, bulk, steps=0):
    """Enclose a physical shear after optional further rotations of a hydrostatic eigengrain."""
    x,y,z = AXES
    for axis,normal in ((1,x),(2,x-y),(0,z))[:steps]:
        other = rotate(grain,rotation(axis,sp.Rational(3,5),sp.Rational(4,5)))
        grain = layer(grain,other,sp.S.Half,normal)
    return tuple(map(Fraction,shear_trials(grain,sp.Rational(bulk))))


@cache
def cone_witness(matrix,core,q,r,reuss=True,four_spokes=False,steps=0,triangle_normal=None):
    """Bracket one attained isotropic shear at the cone's Reuss or Voigt bulk."""
    fine = ring_stiffness(matrix,core,q,r,four_spokes,triangle_normal)
    bulk = (1/(IDENTITY.T*fine.inv()*IDENTITY)[0] if reuss
            else (IDENTITY.T*fine*IDENTITY)[0]/9)
    grain = uniform_bulk_grain(fine,reuss)
    return Fraction(bulk),isotropic_shear_witness(grain,bulk,steps)


def cone_bulk(matrix,core,q,r,reuss):
    """Physical bulk of the axisymmetric cone after compatible rotations."""
    k,m = map(Fraction,matrix)
    l,n = map(Fraction,core)
    q,r = map(Fraction,(q,r))
    d = q*(n-m)
    H = n if reuss else m+d
    bulk_shift = Fraction(4,3)*m*(H-d*(1-r)**2/3)/(H-d*((1-r)**2/3+r*r))
    return k+(1-q)*(l-k)/(1+q*(l-k)/(k+bulk_shift))


def cone_radii(matrix,core,q,bulk,reuss):
    """Return an exact rational radius if available, otherwise a dyadic bracket."""
    from planar_translation_vertices import inverse_shift
    k,m = matrix
    l,n = core
    d = q*(n-m)
    H = n if reuss else m+d
    P = 3*inverse_shift(q,k,l,bulk)/(4*m)
    A = P-1
    leading,linear,constant = d*(3*P+A), -2*A*d, -A*(3*H-d)
    discriminant = linear**2-4*leading*constant
    roots = []
    if not leading:
        if linear:
            roots.append(-constant/linear)
    elif discriminant>=0:
        root = Fraction(isqrt(discriminant.numerator),isqrt(discriminant.denominator))
        if root*root==discriminant:
            roots.extend((-linear+v*root)/(2*leading) for v in (-1,1))
    for radius in roots:
        if 0<=radius<=1 and cone_bulk(matrix,core,q,radius,reuss)==bulk:
            return (radius,)
    left,right = Fraction(0),Fraction(1)
    increasing = n>m
    for _ in range(13):
        mid = (left+right)/2
        mid_bulk = cone_bulk(matrix,core,q,mid,reuss)
        if mid_bulk==bulk:
            return (mid,)
        if (bulk<mid_bulk)==increasing:
            right = mid
        else:
            left = mid
    return left,right


def cone_section(phase1,phase2,f,K,band,steps=0):
    """Enlarge an attained shear interval at an exact bulk using three cone azimuth laws."""
    a,b = tuple(map(Fraction,phase1)),tuple(map(Fraction,phase2))
    f,K = map(Fraction,(f,K))
    low,high = band
    for matrix,core,q in ((a,b,f),(b,a,1-f)):
        for reuss in (True,False):
            K0,K1 = (cone_bulk(matrix,core,q,r,reuss) for r in (0,1))
            if not min(K0,K1)<=K<=max(K0,K1):
                continue
            radii = cone_radii(matrix,core,q,K,reuss)
            for four,normal in ((False,None),(True,None),(False,(0,0,1)),(False,(1,0,0))):
                ends = [cone_witness(matrix,core,q,r,reuss,four,steps,normal) for r in radii]
                bulks,intervals = zip(*ends)
                assert min(bulks)<=K<=max(bulks)
                low = min(low,max(v[1] for v in intervals))
                high = max(high,min(v[0] for v in intervals))
    return low,high
