"""Bulk retest identities, transverse shear residual and a 3D grain exclusion."""

from itertools import product

import numpy as np
import sympy as sp

from finite_staircase_sections import shifted


def planar_retest():
    x = sp.symbols('x')
    s = sp.Rational(2,3)
    h = sp.S.Half
    g = sp.factor(1/shifted(h,2,1,shifted(x,2,1,0)))
    swap = sp.factor(1/shifted(h,2,1,shifted(x,1,2,0)))
    curve = sp.factor(shifted(h,2,1,1/(2/shifted(x,2,1,2)+h)))
    assert sp.factor(curve-2*(x+26)/(x+38))==0
    assert 1/g.subs(x,s)==sp.Rational(17,12) and 1/swap.subs(x,s)==sp.Rational(38,27)
    assert shifted(h,2,1,shifted(s,10,1,0))==sp.Rational(23,16)
    target = sp.Rational(40,29)-sp.Rational(1,100000)
    left = 2*(26-19*target)/(target-2)
    assert left==sp.Rational(1198898,1800029) and curve.subs(x,left)==target
    ratio = ((sp.Rational(3,4)+1-x/2)/(sp.Rational(3,4)+(1+x)/2))**2
    cap = (g.subs(x,left)-g.subs(x,s))*ratio.subs(x,left)*sp.Rational(3,2)
    upper = 1/(swap.subs(x,left)-cap)
    assert upper==sp.Rational(4417044007342354,3138340217268587)
    assert upper-sp.Rational(38,27)<sp.Rational('.00003848')


def cone_and_fiber():
    r,x = sp.symbols('r x',real=True)
    mean2 = (1+2*r*r)/3
    max3 = (1+6*r*r+2*r**3)/9
    assert sp.expand(sp.Rational(3,4)*(4*mean2-4*max3-1+mean2**2)-r*r*(1-r)**2/3)==0
    A = sp.diag((1+2*r)/3,(1-r)/3,(1-r)/3)
    assert sp.factor(sp.trace(A**2)-mean2)==sp.factor(sp.trace(A**3)-max3)==0
    # Tangent at x=2/3 to the harmonic hydrostatic compliance.
    g = sp.factor(1/shifted(sp.S.Half,2,1,sp.Rational(4,3)*shifted(x,2,1,0)))
    at = sp.Rational(2,3)
    assert 1/g.subs(x,at)==sp.Rational(10,7)
    slope = g.diff(x).subs(x,at)
    assert slope==-sp.Rational(3,200)
    tangent = g.subs(x,at)+slope*(x-at)
    margin = -slope*sp.Rational(21,25000)
    for s,a,b in ((2*x,0,sp.S.Half),(2*(1-x),sp.S.Half,1)):
        floor = s*(2*(1-s)/(3+s))**2/(144*(4-x)**2)
        delta = sp.factor(tangent-g+floor-margin)
        assert delta.subs(x,a)>0
        assert all(sp.Poly(p,x).count_roots(a,b)==0 for p in sp.fraction(delta))
    assert at-sp.Rational(21,25000)==sp.Rational(49937,75000)


def stress_cell(d):
    # A finite Fourier model checks both the stress equilibrium space and the
    # residual identity. Its data do not enter the continuum estimates.
    grid = np.array(list(product(range(3),repeat=d)))
    density = np.array([(3*i+2)%7<3 for i in range(len(grid))],float)
    fraction = density.mean()
    X = density-fraction
    ps,ts,zs = [],[],[]
    for index in product((-1,0,1),repeat=d):
        if next((i for i in index if i),0)!=1:
            continue
        direction = np.array(index)/np.linalg.norm(index)
        symbol = np.sqrt(d/(d-1))*(np.outer(direction,direction)-np.eye(d)/d)
        transverse = []
        if d==3:
            u = np.cross(direction,np.eye(3)[np.argmin(np.abs(direction))])
            u /= np.linalg.norm(u)
            v = np.cross(direction,u)
            transverse = [(np.outer(u,u)-np.outer(v,v))/np.sqrt(2),
                          (np.outer(u,v)+np.outer(v,u))/np.sqrt(2)]
        for trig in (np.cos,np.sin):
            wave = np.sqrt(2/len(grid))*trig(2*np.pi*(grid@np.array(index))/3)
            ps.append(wave)
            ts.append(np.outer(wave,symbol.ravel()).ravel())
            zs.extend(np.outer(wave,B.ravel()).ravel() for B in transverse)
    P,T = np.array(ps).T,np.array(ts).T
    Z = np.array(zs).T if zs else np.empty((T.shape[0],0))
    pressure = np.column_stack((P,np.zeros((len(grid),Z.shape[1]))))
    shear = np.column_stack((-T,Z))
    U = T@(P.T@X)
    chi = np.repeat(density,d*d)
    x = np.vdot(U,chi*U)/np.vdot(X,X)
    R = np.r_[T.T@(chi*U)-x*(P.T@X),-Z.T@(chi*U)]
    assert np.linalg.norm(R)>1e-3
    for k,m,l,n in ((1,1,2,2),(2,1,1,3),(3,4,1,2)):
        beta = 2*(d-1)/d
        b0,b1,c0,c1 = 1/k,1/l-1/k,1/(beta*m),(1/n-1/m)/beta
        b,c = b0+b1*density,c0+c1*chi
        L = pressure.T@(b[:,None]*pressure)+shear.T@(c[:,None]*shear)
        load = pressure.T@b
        J = b.mean()-load@np.linalg.solve(L,load)/len(grid)
        coef = -b1/(fraction*b0+(1-fraction)/l+c0+x*c1)
        harmonic = 1/shifted(fraction,l,k,1/(c0+x*c1))
        deficit = (coef*c1)**2*(R@np.linalg.solve(L,R))/len(grid)
        assert abs(harmonic-J-deficit)<1e-13


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    planar_retest()
    cone_and_fiber()
    for dimension in (2,3):
        stress_cell(dimension)
    print("Bulk retest, sharp cone residual and the spatial exclusion x < 49937/75000 verified.")
