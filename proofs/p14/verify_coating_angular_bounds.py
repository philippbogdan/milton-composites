"""Check the sharp two- and three-dimensional coating diagrams and the spatial class exclusions."""

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

import sympy as sp

from coating_angular_bounds import coating_fourth_range, stratified_shear_band
from finite_staircase_sections import shear_shift, shifted


def harmonic_projection():
    # A symmetric order-four tensor is encoded by its quartic form on one vector.
    x,y,z = variables = sp.symbols("x y z")
    a,b = sp.symbols("a b")
    D = (a,b,-a-b)
    radius = x*x+y*y+z*z
    quadratic = sum(t*v*v for t,v in zip(D,variables))
    lap = lambda p: sum(p.diff(v,2) for v in variables)
    quartic = quadratic**2
    harmonic = sp.expand(quartic-radius*lap(quartic)/14+radius**2*lap(lap(quartic))/280)
    assert sp.expand(lap(harmonic))==0
    norm = 0
    for powers,coefficient in sp.Poly(harmonic,*variables).terms():
        count = sp.factorial(4)/sp.prod(sp.factorial(j) for j in powers)
        norm += coefficient**2/count
    s2 = 3*sum(t*t for t in D)/2
    assert sp.factor(norm-sp.Rational(8,35)*s2**2)==0
    assert sp.factor(sum(t**2 for t in D)**3-6*sum(t**3 for t in D)**2
                     -2*(a-b)**2*(b-D[2])**2*(D[2]-a)**2)==0
    p = sp.Symbol("p")
    assert sp.factor(sp.legendre(4,p)-(35*sp.legendre(2,p)**2-10*sp.legendre(2,p)-7)/18)==0
    s,w = sp.symbols("s w")
    var = 4*s*s/45+8*s**3/63+8*w*s*s/35-4*s**4/9
    assert sp.factor(var-4*s*s*(18*w-35*s*s+10*s+7)/315)==0
    for q in [F(1,4),F(1,2),F(7,8)]:
        assert coating_fourth_range(3,q,0)==(0,7*q/12)
        assert coating_fourth_range(3,q,1)==coating_fourth_range(2,q,1)==(q,q)


def normalized_moment_blocks():
    a,b,c = sp.symbols("a b c")
    ts = (a,b,1-a-b)
    eig = [sp.Rational(7,5)*(sp.Rational(1,3)-t) for t in ts]
    def moment(F,G):
        D = sp.diag(*eig)
        return ((sp.trace(F)*sp.trace(G)+2*sp.trace(F*G))/15+
                (sp.trace(F)*sp.trace(D*G)+sp.trace(G)*sp.trace(D*F)+
                 2*sp.trace(D*(F*G+G*F)))/7)
    basis = [sp.diag(*[int(i==j) for j in range(3)]) for i in range(3)]
    for i,j in ((1,2),(0,2),(0,1)):
        Fij = sp.zeros(3)
        Fij[i,j] = Fij[j,i] = 1/sp.sqrt(2)
        basis.append(Fij)
    mat = sp.Matrix(6,6,lambda i,j: 5*moment(basis[i],basis[j]))
    N = sp.Matrix([[3-6*ts[0],ts[2],ts[1]], [ts[2],3-6*ts[1],ts[0]],
                   [ts[1],ts[0],3-6*ts[2]]])
    assert (mat-sp.diag(N,*(2*t for t in ts))).applyfunc(sp.expand)==sp.zeros(6)
    lam = sp.Symbol("L")
    Fz = sp.diag(-sp.Rational(3,7),-sp.Rational(3,7),sp.Rational(4,7))
    assert sp.factor(moment(Fz,Fz)+lam*Fz[2,2]**2-8*(3+10*lam)/245)==0


def zero_field_cap():
    g = sp.Symbol("g")
    k, cap = sp.Rational(17,50),sp.Rational(29477,100000)
    top = (4-5*g)/3
    s2 = sp.Rational(147,50)*(top**2+(1-top)**2-sp.Rational(1,3))
    # g up to 1/5 admits top=1. Above 1/5 the bound is a cubic.
    assert (sp.Rational(49,25)+k)/5 < cap+k/2
    residual = sp.Poly(cap+k/2-g*(s2+k),g)
    assert residual.count_roots(sp.Rational(1,5),sp.S.Half)==0 and residual.eval(sp.S.Half)>0
    assert sp.Rational(13,20)*(sp.Rational(3,8)+k)<cap+k/2
    root = (5+3*sp.sqrt(30))/35
    assert root**2 < sp.Rational(3,8)
    assert 18/(35-5/root) < sp.Rational(7,10)


def robust_low_density():
    """Enclose the two-variable polynomial inequalities on exact rational rectangles."""
    k, target = F(2,5),F(13,25)
    pending = [(F(0),F(1,2),F(0),F(1))]
    verified = 0
    while pending:
        l,r,a,b = pending.pop()
        lo,hi = -6*b/5, (4-5*l)/3+2*b/5
        small,large = max(lo,1-2*hi), min(hi,1-2*lo)
        eigen_cap = F(147,50)*(small**2+large**2+(1-small-large)**2-F(1,3))
        axial_cap = F(3,8)*(1+18*b/5)**2
        s2 = min((3-4*l)**2,max(axial_cap,eigen_cap))
        if min(F(1),r*s2)+k*r-25*l*a*a <= target:
            verified += 1
        elif r-l >= b-a:
            mid = (l+r)/2
            pending.extend(((l,mid,a,b),(mid,r,a,b)))
        else:
            mid = (a+b)/2
            pending.extend(((l,r,a,mid),(l,r,mid,b)))
    assert verified==887
    w = sp.Symbol("w")
    high = (sp.Rational(13,20)+7*w/20)*(sp.Rational(31,40)+7*w/10)-25*w*w/2
    assert sp.discriminant(sp.Rational(13,25)-high,w)<0


def tangent_for_pure_grains():
    s = sp.Symbol("s")
    floor = (35*s*s-10*s-7)/18
    line = sp.Rational(9,10)*s*s-sp.Rational(17,40)
    # Below the zero of floor, line is negative. Above it, floor**2 bounds line.
    assert ((5+3*sp.sqrt(30))/35)**2 < sp.Rational(17,36)
    poly = sp.Poly(floor**2-line,s)
    assert poly.count_roots(sp.S.Zero,sp.S.One)==0 and poly.eval(1)>0
    for x in (sp.S.Half,sp.S.One):
        assert (sp.Rational(7,2)+5*x)/12 >= sp.Rational(9,10)*x-sp.Rational(17,80)


def stratum_construction():
    source = Path(__file__).with_name("stratified_normal_laws.json")
    data = json.loads(source.read_text())
    low,high = map(F,(data["low"],data["high"]))
    share = (high-F(1,2))/(high-low)
    assert 0 < share < 1 and share*low+(1-share)*high==F(1,2)
    x = F(0)
    for g,law,volume in zip((low,high),data["laws"],(share,1-share)):
        moments = [F(0)]*8
        for (nx,ny,nz),weight in law:
            weight = F(weight)
            assert weight>0
            a,b,c = nx*nx,ny*ny,nz*nz
            d = a+b+c
            # Each entry has equal weight on (nx,+ny,nz) and (nx,-ny,nz).
            modes = ((35*c*c-30*c*d+3*d*d,8*d*d), (nx*nz*(7*c-3*d),d*d),
                     ((a-b)*(7*c-d),d*d),(nx*nz*(a-3*b),d*d),
                     (a*a-6*a*b+b*b,d*d),(3*c-d,2*d),(nx*nz,d),(a-b,d))
            for i,(numer,denom) in enumerate(modes):
                moments[i] += weight*F(numer,denom)
        assert sum(F(w) for _,w in law)==1
        lam=1-2*g
        assert moments[:5]==[lam/(1+lam),0,0,0,0]
        axial=(1+lam)*moments[5]-lam
        s2=axial**2+(1+lam)**2*(3*moments[6]**2+F(3,4)*moments[7]**2)
        x += volume*g*s2
    assert x==F(data["x"])
    print("Two-stratum witness",float(x),"at zero fourth energy")


def finite_sections():
    f = F(1,2)
    for other,small,cuts,witnesses in (
        ((F(1247,1250),F(5001,5000)),False,(".4334214",".5664423"),(F(13,30),F(17,30))),
        ((F(23,25),F(101,100)),True,(".4026659",".5892632"),(F(".39"),F(".60"))),
    ):
        matrix=(F(1),F(1))
        l,n=other
        bulks=[shifted(f,l,1,4*s/3) for s in (F(1),n)]
        shears=[shifted(f,n,1,shear_shift(3,*phase)) for phase in (matrix,other)]
        target=sum(shears)/2
        t0,t1=map(F,cuts)
        def at(t):
            return bulks[0]+t*(bulks[1]-bulks[0])
        for t in (t0,witnesses[0]):
            lower,_=stratified_shear_band(matrix,other,at(t),equal_fraction_grains=small)
            assert lower>target
        for t in (t1,witnesses[1]):
            _,upper=stratified_shear_band(matrix,other,at(t),equal_fraction_grains=small)
            assert upper<target
        # An actual coating of the two isotropic endpoint materials at the target shear
        # places the nonempty class interval between the two excluded cuts.
        s0=shear_shift(3,bulks[0],shears[0])
        weight=(target-shears[0])*(shears[1]+s0)/((shears[1]-shears[0])*(target+s0))
        assert 0<weight<1
        anchor=shifted(weight,bulks[1],bulks[0],4*shears[0]/3)
        assert at(t0)<anchor<at(t1)
        print("Class cuts",other,cuts,"at shear",target)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    harmonic_projection()
    normalized_moment_blocks()
    zero_field_cap()
    robust_low_density()
    tangent_for_pure_grains()
    stratum_construction()
    finite_sections()
