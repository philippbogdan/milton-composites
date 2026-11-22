"""Finite-contrast shear sections from attainable second and fourth angular energies."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from finite_staircase_sections import shear_shift, shifted, square_crystal_shear_bounds
from planar_translation_vertices import inverse_shift
from spatial_shear_comparison import upper_quadratic_ratio


def shift_parts(dimension, inverse, k2, m2, m4):
    """Numerator and positive denominator of a conditional three-point shift."""
    if dimension==2:
        if inverse:
            return 2*k2+m4,1
        return k2*m4,k2+2*m4
    if dimension!=3:
        raise ValueError("Use dimension two or three")
    if inverse:
        return 2*(40*k2*m2+2*k2*m4+21*m2*m4),56*k2+48*m2+15*m4
    return 15*k2*m2+48*k2*m4+56*m2*m4,2*(21*k2+2*m2+40*m4)


def conditional_shifts(dimension, matrix, core, z2, z4):
    """Enclose the physical shear shift at any feasible angular point."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    z2,z4 = F(z2),F(z4)
    if min(k,m,l,n)<=0 or not 0<=z2<=1 or not 0<=z4<=1:
        raise ValueError("Require positive phases and angular fractions between zero and one")
    upper_num,upper_den = shift_parts(dimension,False,k+(l-k)*z2,m+(n-m)*z2,m+(n-m)*z4)
    inv_num,inv_den = shift_parts(dimension,True,(1-z2)/k+z2/l,(1-z2)/m+z2/n,(1-z4)/m+z4/n)
    return inv_den/inv_num,upper_num/upper_den


def upper_chain(points):
    highest = {}
    for x,y in points:
        highest[x] = max(highest.get(x,y),y)
    chain = []
    for x,y in sorted(highest.items()):
        while len(chain)>=2:
            (a,b),(c,d) = chain[-2:]
            if (d-b)*(x-c)>(y-d)*(c-a):
                break
            chain.pop()
        chain.append((x,y))
    return tuple(chain)


@lru_cache(maxsize=256)
def upper_vertices(dimension, f):
    """A concave polygonal path of realizable isotropic angular statistics."""
    from verify_aligned_honeycomb_edge import attained_with_tiles
    if dimension==3 and 2*f==1:
        from spatial_support_sections import UPPER_ANGLES
        return upper_chain(UPPER_ANGLES)
    edge = attained_with_tiles(dimension,f)
    edge = F((10**8*edge).__floor__(),10**8)
    if dimension==2:
        # The nested perpendicular coatings reach the full laminate plateau.
        zero_fourth = 1-f/4
    elif dimension==3:
        # Phase exchange takes a zero-fourth-field construction to fourth statistic one.
        from spatial_hexagon_cancellation import cone_extent
        p = 1-f
        zero_fourth = max(f*F(".3748"), cone_extent(p))
        if p>=F(107,315):
            zero_fourth = max(zero_fourth,f*(8259*p-1819)/(9600*p))
        if p>=F(3,8):
            zero_fourth = max(zero_fourth,f*(9961*p-2601)/(10000*p))
    else:
        raise ValueError("Use dimension two or three")
    points = [(F(0),edge),(1-zero_fourth,F(1)),(F(1),F(1))]
    if dimension==2 and 2*f==1:
        points.append((F(".028691"),F(".982890")))
    return upper_chain(points)


def path_maximum(dimension, phases, path, start, stop, inverse):
    """Upper enclosure for the largest shift or reciprocal shift on a path segment."""
    (k,m),(l,n) = phases
    if inverse:
        k,m,l,n = 1/k,1/m,1/l,1/n
    candidates = []
    for (a,b),(c,d) in zip(path,path[1:]):
        left,right = max(a,start),min(c,stop)
        if left>right:
            continue
        def parts(z):
            w = b+(z-a)*(d-b)/(c-a)
            return shift_parts(dimension,inverse,k+(l-k)*z,m+(n-m)*z,m+(n-m)*w)
        candidates.append(upper_quadratic_ratio(parts,left,right))
    return max(candidates)


def statistic_range(dimension, matrix, core, u):
    """Possible second statistics at bulk shift beta*(m+(n-m)*u)."""
    k,m = matrix
    l,n = core
    trial_shear = m+(n-m)*u
    lower = u
    if dimension==2:
        largest_bulk = max(k,l)
        lower = u*(n+largest_bulk)/(trial_shear+largest_bulk)
    return lower,n*u/trial_shear


def height(path,z):
    """Fourth statistic on a piecewise linear path at second statistic z."""
    for (a,b),(c,d) in zip(path,path[1:]):
        if a<=z<=c:
            return b+(z-a)*(d-b)/(c-a)
    raise ValueError("Outside the angular polygon")


def planar_interior_shifts(matrix,core,xs,zs):
    """Enclose the shear shift on a rectangle of second and fourth statistics."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    xs,zs = tuple(map(F,xs)),tuple(map(F,zs))
    if min(k,m,l,n)<=0 or not (len(xs)==len(zs)==2 and 0<=xs[0]<=xs[1]<=1 and 0<=zs[0]<=zs[1]<=1):
        raise ValueError("Require positive phases and ordered angular intervals in [0,1]")
    # For every translation the largest upper shear occurs at the same corner.
    x = xs[1] if l>=k else xs[0]
    z = zs[1] if n>=m else zs[0]
    kb,kh = k+(l-k)*x,l+(k-l)*x
    mb,mh = m+(n-m)*z,n+(m-n)*z
    left,right = -1/max(k,l),1/max(m,n)
    unit = 10**12
    def root_floor(value):
        return F(isqrt(int(value*unit**2)),unit)
    A = abs(l-k)*root_floor(x*(1-x))
    B = abs(n-m)*root_floor(z*(1-z))
    trials = [left,F(0),right]
    if A or B:
        stationary = (A*(mb+m*n*right)-B*kb)/(2*A*m*n+B*k*l)
        trials.append(max(left,min(right,stationary)))
    def inverse_shift_at(tau):
        r = right-2*tau
        bk = 1/kb if k==l or x in (0,1) else (1+tau*kh)/(kb+tau*k*l)
        bm = 1/mb if m==n or z in (0,1) else (1+r*mh)/(mb+r*m*n)
        return 2*bk+bm
    upper = 1/max(inverse_shift_at(tau) for tau in trials)

    k0,l0,m0,n0 = 1/k,1/l,1/m,1/n
    ds,dk = n0-m0,l0-k0
    zz = min(z*(1-z) for z in zs)
    peak = min(max(F(1,2),xs[0]),xs[1])
    # Round the positive term down and the subtracted cross term up.
    root_z = root_floor(zz)
    root_x = root_floor(peak*(1-peak))+1/F(unit) if 0<peak<1 else F(0)
    gain = max(F(0),abs(ds)*root_z-2*abs(dk)*root_x)**2
    cost = max(n0+max(n0,m0)+2*max(k0,l0)-ds*z for z in zs)
    inv = 2*max(k0+dk*x for x in xs)+max(m0+ds*z for z in zs)-gain/cost
    return 1/inv,upper


def planar_interior_section(matrix,core,f,first,last):
    """A shear interval attained throughout [first,last], or None if the trials do not overlap.

    The physical bulk is H_f(l,k;m+(n-m)*u) for first <= u <= last.
    """
    matrix,core = tuple(map(F,matrix)),tuple(map(F,core))
    f,first,last = map(F,(f,first,last))
    if not (min(*matrix,*core)>0 and matrix[0]!=core[0] and matrix[1]<core[1]
            and 0<f<1 and 0<=first<=last<=1):
        raise ValueError("Require distinct bulks, higher shear in the core and a normalized bulk-shift interval")
    xs = (statistic_range(2,matrix,core,first)[0],statistic_range(2,matrix,core,last)[1])
    up = upper_vertices(2,f)
    down = tuple((1-x,1-z) for x,z in reversed(upper_vertices(2,1-f)))
    def box(path):
        return planar_interior_shifts(matrix,core,xs,[height(path,x) for x in xs])
    m,n = matrix[1],core[1]
    low,high = shifted(f,n,m,box(down)[1]),shifted(f,n,m,box(up)[0])
    return (low,high) if low<=high else None


def normal_moment_stiffness(matrix,core,q,w2,h):
    """Orthotropic half-stiffness at squared mean w2 and second moment h of cos(2 theta)."""
    k,m = matrix
    l,n = core
    a = F(1)/(k+m)
    inverse_shear = F(1)/m
    b = inverse_shear-(inverse_shear-a)*h
    d = 1+q*b*(n-m)
    shear = m+(1-q)*(n-m)/d
    v2 = q*q*a*a*w2*(n-m)**2/d**2
    gamma = (1-q)*(l-k)/(1+q*(l-k)*(a-q*a*a*w2*(n-m)/d))
    hydro = k+gamma
    axial = shear+gamma*v2
    cross2 = gamma**2*v2
    transverse = m+(1-q)*(n-m)/(1+q*(n-m)*(a+(inverse_shear-a)*h))
    return hydro,axial,transverse,cross2


def _two_normal_stiffness(matrix,core,q,t):
    return normal_moment_stiffness(matrix,core,q,t,t)


def _harmonic_grain_moduli(matrix,core,q,t):
    """Square-grain bulk and principal shears after the diagonal quarter-turn pairing."""
    hydro,axial,transverse,cross2 = _two_normal_stiffness(matrix,core,q,t)
    return hydro-cross2/axial,axial-cross2/(hydro+transverse),transverse


def _harmonic_grain(matrix,core,f,u):
    m,n = matrix[1],core[1]
    x = n*u/(m+(n-m)*u)
    if x<=1-f:
        return matrix,core,1-f,x/(1-f)
    return core,matrix,f,(1-x)/f


def planar_harmonic_point(matrix,core,f,u):
    """Bulk and outward bounds on one attained shear. u runs from the softer to the stiffer shear shift."""
    matrix,core = tuple(map(F,matrix)),tuple(map(F,core))
    f,u = map(F,(f,u))
    if min(*matrix,*core)<=0 or not (0<=f<=1 and 0<=u<=1):
        raise ValueError("Require positive moduli and normalized fraction and bulk shift in [0,1]")
    k,m = matrix
    l,n = core
    if f==0 or f==1 or m==n:
        shear = n if f==1 else m
        return shifted(f,l,k,shear),shear,shear
    if m>n:
        return planar_harmonic_point(core,matrix,1-f,u)
    K,D,G = _harmonic_grain_moduli(*_harmonic_grain(matrix,core,f,u))
    return K,*square_crystal_shear_bounds(K,D,G)


def _excluded_translation(v,grain,stress):
    """Rule out a polycrystal shear translation by its affine and determinant minors."""
    A,D,G,B2 = grain
    if stress:
        # The entries now represent inverse half-stiffness.
        left,right = -A,min(D,G)
        constant,slope = D*G-v*v,2*v-D-G
        lines = [(constant,slope)]
        coeff = (A*constant-B2*G,constant+A*slope+B2,slope)
    else:
        left,right = F(0),min(D,G)
        a,b = -v*v,A+2*v
        c,d = D*G-v*v,2*v-D-G
        lines = [(a,b),(c,d)]
        coeff = (a*c,a*d+b*c-B2*G,b*d+B2)
    for intercept,slope in lines:
        if slope>0:
            left = max(left,-intercept/slope)
        elif slope<0:
            right = min(right,-intercept/slope)
        elif intercept<0:
            return True
    if right<left:
        return True
    a,b,c = coeff
    points = [left,right]
    if c<0:
        points.append(max(left,min(right,-b/(2*c))))
    return all(a+x*(b+c*x)<0 for x in points)


def _polycrystal_ceiling(material,limit,stress):
    lo,hi = F(0),limit
    for _ in range(42):
        mid = (lo+hi)/2
        if _excluded_translation(mid,material,stress):
            hi = mid
        else:
            lo = mid
    return hi


def planar_harmonic_witnesses(matrix,core,f,u):
    """At the harmonic grain's Reuss bulk, upper-bound its least and lower-bound its greatest isotropic shear."""
    matrix,core = tuple(map(F,matrix)),tuple(map(F,core))
    f,u = map(F,(f,u))
    if min(*matrix,*core)<=0 or not (0<=f<=1 and 0<=u<=1):
        raise ValueError("Require positive moduli and normalized fraction and bulk shift in [0,1]")
    m,n = matrix[1],core[1]
    if f in (0,1) or m==n:
        return planar_harmonic_point(matrix,core,f,u)
    if m>n:
        return planar_harmonic_witnesses(core,matrix,1-f,u)
    A,D,G,B2 = grain = _two_normal_stiffness(*_harmonic_grain(matrix,core,f,u))
    det = A*D-B2
    inverse = D/det,A/det,1/G,B2/det**2
    return det/D,_polycrystal_ceiling(grain,n,False),1/_polycrystal_ceiling(inverse,1/m,True)


def include_planar_harmonic_section(lower,higher,high_fraction,K,band):
    """Add the paired laminate, its orthotropic box and the translated trials."""
    shift = inverse_shift(high_fraction,higher[0],lower[0],K)
    u = (shift-lower[1])/(higher[1]-lower[1])
    _,point_low,point_high = planar_harmonic_point(lower,higher,high_fraction,u)
    _,least,greatest = planar_harmonic_witnesses(lower,higher,high_fraction,u)
    low,high = min(band[0],point_high,least),max(band[1],point_low,greatest)
    interval = planar_interior_section(lower,higher,high_fraction,u,u)
    return (low,high) if interval is None else (min(low,interval[0]),max(high,interval[1]))


def at_shift(dimension, matrix, core, f, u):
    """Guaranteed physical shear interval at normalized bulk shift u, higher shear in core."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    f,u = F(f),F(u)
    if dimension not in (2,3) or not (0<m<n and min(k,l)>0 and k!=l and 0<f<1 and 0<=u<=1):
        raise ValueError("Require distinct bulks, higher core shear and a nontrivial fraction")
    start,stop = statistic_range(dimension,(k,m),(l,n),u)
    upper = upper_vertices(dimension,f)
    lower = tuple((1-a,1-b) for a,b in reversed(upper_vertices(dimension,1-f)))
    phases = (k,m),(l,n)
    lo_shift = path_maximum(dimension,phases,lower,start,stop,False)
    hi_shift = 1/path_maximum(dimension,phases,upper,start,stop,True)
    if lo_shift>hi_shift:
        return None
    return shifted(f,n,m,lo_shift),shifted(f,n,m,hi_shift)


def at_bulk(dimension, phase1, phase2, fraction1, bulk):
    """Use paths of equal-fraction mixtures to reach a specified effective bulk."""
    a,b = tuple(map(F,phase1)),tuple(map(F,phase2))
    f,K = F(fraction1),F(bulk)
    if dimension not in (2,3) or min(*a,*b)<=0 or not 0<=f<=1:
        raise ValueError("Require positive planar or spatial phases and a volume fraction in [0,1]")
    if a[1]<b[1]:
        a,b,f = b,a,1-f
    if a[1]==b[1] or a[0]==b[0] or f in (0,1):
        from finite_staircase_sections import attainable_interval
        return attainable_interval(dimension,a,b,f,K)
    beta = F(2*(dimension-1),dimension)
    if not shifted(f,a[0],b[0],beta*b[1])<=K<=shifted(f,a[0],b[0],beta*a[1]):
        return None
    x = inverse_shift(f,a[0],b[0],K)
    return at_shift(dimension,b,a,f,(x/beta-b[1])/(a[1]-b[1]))


def planar_extrema_boxes(matrix, core, f, u):
    """Bracket each actual extremum wherever the corresponding fourth harmonic saturates."""
    k,m = map(F,matrix)
    l,n = map(F,core)
    f,u = F(f),F(u)
    if not (min(k,l)>0 and l!=k and 0<m<n and 0<f<1 and 0<=u<=1):
        raise ValueError("Require a nontrivial positive planar pair with higher core shear")
    a,b = statistic_range(2,(k,m),(l,n),u)
    kl = min(1/((1-z)/k+z/l) for z in (a,b))
    kh = max(k+(l-k)*z for z in (a,b))
    floor_top = next(z for z,w in upper_vertices(2,f) if w==1)
    end_bottom = 1-next(z for z,w in upper_vertices(2,1-f) if w==1)
    boxes = []
    for r,attained in ((m,b<=end_bottom),(n,a>=floor_top)):
        boxes.append(tuple(shifted(f,n,m,shear_shift(2,t,r)) for t in (kl,kh))
                     if attained else None)
    return tuple(boxes)


@lru_cache(maxsize=512)
def fourth_deficit(f, z):
    """A necessary lower bound on 1-z4 when the second statistic is at most z."""
    from verify_spatial_edge_identity import slice_majorant
    # Only a thin interval at each edge can improve the elementary zero floor.
    if z>F(1,10000):
        return F(0)
    threshold = 4*(5-2*f)/735
    def excluded(e):
        return any(slice_majorant(f,z,e,order)<threshold for order in (20,24))
    if not excluded(F(0)):
        return F(0)
    lo,hi = F(0),F(1)
    for _ in range(22):
        mid = (lo+hi)/2
        if excluded(mid):
            lo = mid
        else:
            hi = mid
    return lo


def restrict_spatial_shear(matrix, core, f, u, low, high):
    """Intersect a physical interval with the spatial mixed determinant and shear tests."""
    k,m = matrix
    l,n = core
    start,stop = statistic_range(3,matrix,core,u)
    for inverse,deficit in ((False,fourth_deficit(f,stop)),(True,fourth_deficit(1-f,1-start))):
        if deficit==0:
            continue
        w = deficit if inverse else 1-deficit
        bound = path_maximum(3,((k,m),(l,n)),((0,w),(1,w)),start,stop,inverse)
        if inverse:
            low = max(low,shifted(f,n,m,1/bound))
        else:
            high = min(high,shifted(f,n,m,bound))
    return low,high
