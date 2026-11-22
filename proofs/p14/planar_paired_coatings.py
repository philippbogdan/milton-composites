"""Attained sections from a single layer of two planar orthotropic coatings."""

import csv
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from math import ceil, floor, isqrt
from pathlib import Path

from finite_staircase_sections import at_bulk, edge, shear_shift, shifted


def reflected_coating(phase_a,phase_b,inside_b,hard_fraction,mean,second):
    """Fine orthotropic grain with prescribed first two moments of the doubled-angle cosine."""
    k,m=map(F,phase_a if inside_b else phase_b)
    l,n=map(F,phase_b if inside_b else phase_a)
    share=hard_fraction if inside_b else 1-hard_fraction
    q=1-share
    assert mean**2<=second<=1
    a=1/(k+m)
    g22=a*second+(1-second)/m
    g33=a*(1-second)+second/m
    dk,dm=l-k,n-m
    det=(1+q*a*dk)*(1+q*g22*dm)-(q*a*mean)**2*dk*dm
    return (k+share*dk*(1+q*g22*dm)/det,-share*q*a*mean*dk*dm/det,
            m+share*dm*(1+q*a*dk)/det,m+share*dm/(1+q*g33*dm))


def _coating_tensor(first,second,share,cos1,cos2,w):
    """Return the signed orthotropic entries after coating with two reflected normal pairs."""
    a,b,d,g=second
    det=a*d-b*b
    s00,s01,s11,sg=d/det,-b/det,a/det,1/g
    def green(v):
        x,y=s00-v*s01,s01-v*s11
        den=x-v*y+(1-v*v)*sg
        return s00-x*x/den,s01-x*y/den,s11-y*y/den,sg-(1-v*v)*sg*sg/den
    g00,g01,g11,gs=(w*x+(1-w)*y for x,y in zip(green(cos1),green(cos2)))
    da,db,dd,dg=(x-y for x,y in zip(first,second))
    minor=da*dd-db*db
    p=1-share
    den=1+p*(da*g00+2*db*g01+dd*g11)+p*p*minor*(g00*g11-g01*g01)
    hydro=a+share*(da+p*minor*g11)/den
    cross=b+share*(db-p*minor*g01)/den
    axial=d+share*(dd+p*minor*g00)/den
    return hydro,cross,axial,g+share*dg/(1+p*dg*gs)


def coating_pair(first,second,share,cos1,cos2,w):
    """The second grain coats the first using two reflected normal pairs."""
    hydro,cross,axial,diagonal = _coating_tensor(first,second,share,cos1,cos2,w)
    return hydro,axial,diagonal,cross*cross


@cache
def fourth_order_grain(matrix,core,p):
    """Square-grain bulk and shear enclosure for the two different-density tiles."""
    from finite_staircase_sections import square_crystal_shear_bounds

    k,m = map(F,matrix)
    p = F(p)
    c = p/(1+p)
    b = (1-p)/2
    a_plus,a_minus = p+b,p+b/(1+c)
    x_plus,x_minus = p+b/2,p-b*c/(1-c*c)
    zero = (k,F(0),m,m)
    fine_plus = reflected_coating(matrix,core,False,a_plus,F(0),F(0))
    fine_minus = reflected_coating(matrix,core,False,a_minus,F(0),F(1))
    plus = _coating_tensor(fine_plus,zero,x_plus/a_plus,-1,-1,1)
    minus = _coating_tensor(fine_minus,zero,x_minus/a_minus,c,c,1)
    weight = (p-x_minus)/(x_plus-x_minus)
    hydro,cross,axial,diagonal = _coating_tensor(plus,minus,weight,1,1,1)
    # An equal layer with its quarter turn, normal along a diagonal, decouples the bulk.
    bulk = hydro-cross**2/axial
    square_axial = axial-cross**2/(hydro+diagonal)
    return bulk,*square_crystal_shear_bounds(bulk,square_axial,diagonal)


def grain_for(row):
    c=int(row["contrast"])
    a=(c,1) if row["ordering"]=="opposed" else (1,1)
    b=(1,c) if row["ordering"]=="opposed" else (c,c)
    h,l=F(row["high_fraction"]),F(row["low_fraction"])
    share=(F(1,2)-l)/(h-l)
    assert 0<l<F(1,2)<h<1
    one=reflected_coating(a,b,int(row["high_core"]),h,F(row["high_mean"]),F(row["high_second"]))
    two=reflected_coating(a,b,int(row["low_core"]),l,F(row["low_mean"]),F(row["low_second"]))
    c1,c2,w=(F(row[k]) for k in ("outer_cos1","outer_cos2","outer_weight"))
    assert max(abs(c1),abs(c2))<=1 and 0<=w<=1
    if not int(row["high_inside"]):
        one,two,share=two,one,1-share
    return a,b,coating_pair(one,two,share,c1,c2,w)


def matrix_points(a,b):
    return [(shifted(F(1,2),F(other[0]),F(mat[0]),F(mat[1])),
             shifted(F(1,2),F(other[1]),F(mat[1]),shear_shift(2,*map(F,mat))))
            for mat,other in ((a,b),(b,a))]


@cache
def knots(contrast,opposed,upper):
    from verify_aligned_honeycomb_edge import attained_with_tiles
    a=(contrast,1) if opposed else (1,1)
    b=(1,contrast) if opposed else (contrast,contrast)
    grid={}
    for mat,other in ((a,b),(b,a)):
        k,lo,hi=edge(2,tuple(map(F,mat)),tuple(map(F,other)),F(1,2),
                     statistic=attained_with_tiles,certified_cells=True)
        grid[k]=hi if upper else lo
    side="upper" if upper else "lower"
    select=max if upper else min
    spans=[]
    with Path(__file__).with_name("planar_paired_coatings.csv").open() as handle:
        for row in csv.DictReader(handle):
            if (int(row["contrast"]),row["ordering"]=="opposed",row["side"])==(contrast,opposed,side):
                k,m=F(row["bulk"]),F(row["shear"])
                grid[k]=select(m,grid.get(k,m))
                _,_,(A,D,_,B2)=grain_for(row)
                left=A-B2/D
                radius=(A+D)**2-4*B2
                unit=10**12
                right=(A-D+F(isqrt(int(radius*unit**2)),unit))/2
                # Add short rational coordinates strictly inside the certified bulk range.
                l=F(ceil(left*10**8),10**8);r=F(floor(right*10**8),10**8)
                if l<=r:
                    for x in (l,r):
                        grid[x]=select(m,grid.get(x,m))
                    spans.append((min(l,k),max(r,k),m))
    p,q=matrix_points(a,b)
    for x in grid:
        grid[x]=select(grid[x],at_bulk(2,p,q,x),*(m for l,r,m in spans if l<=x<=r))
    # A direct coating of two outer knots can already pass the intervening witness.
    hull=[]
    for x in sorted(grid):
        hull.append(x)
        while len(hull)>=3:
            i,j,k=hull[-3:]
            one,two=(i,grid[i]),(k,grid[k])
            direct=select(at_bulk(2,one,two,j),at_bulk(2,two,one,j))
            if direct!=select(direct,grid[j]):
                break
            hull.pop(-2)
    return hull,{k:grid[k] for k in hull}


def section(contrast,opposed,bulk):
    bounds=[]
    for upper in (False,True):
        keys,grid=knots(contrast,opposed,upper)
        if bulk in grid:
            bounds.append(grid[bulk])
            continue
        j=bisect_left(keys,bulk)
        if not 0<j<len(keys):
            return None
        k,l=keys[j-1:j+1]
        a,b=(k,grid[k]),(l,grid[l])
        bounds.append((max if upper else min)(at_bulk(2,a,b,bulk),at_bulk(2,b,a,bulk)))
    return tuple(bounds)
