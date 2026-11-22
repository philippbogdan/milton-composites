"""Exact comparison of the two planar disk arcs for the optical examples."""
from math import comb
import sympy as sp

f,r,x,y=sp.symbols("f r x y", real=True)
p,q=-15+sp.I,1+sp.I

def loss(inc,host,area):
    t=(inc-host)/(inc+host)
    z=sp.cancel(host*(1-r*t*t+area*t)/(1-r*t*t-area*t))
    return sp.factor(sp.im(z))

def bernstein(poly):
    P=sp.Poly(poly,x,y)
    m,n=P.degree(x),P.degree(y)
    return [sum(c*sp.Rational(comb(i,a),comb(m,a))*sp.Rational(comb(j,b),comb(n,b))
                for (a,b),c in P.terms() if a<=i and b<=j)
            for i in range(m+1) for j in range(n+1)]

one,two=loss(p,q,f),loss(q,p,1-f)
L=1+72*f/(7-4*f)
assert sp.factor((L-one).subs(r,sp.Rational(65,96)-5*f/6))==0
expected=8*f*(80*f+96*r-65)**2
assert sp.cancel((L-one)*(7-4*f)*sp.denom(one)-expected)==0
opposite=sp.cancel((L-two)*(7-4*f)*sp.denom(two)/8)
t=sp.Rational(4,25)+sp.Rational(6,25)*x
coeff=bernstein(opposite.subs({f:t,r:t*y},simultaneous=True))
assert min(coeff)>0
print("Least Bernstein coefficient for the opposite arc:",min(coeff))
F=sp.Rational(1,100)
f0=1-F
rs=(35*sp.sqrt(113)-100)/352+(25+5*sp.sqrt(113))*F/88
L2=1+8*F*(52+5*sp.sqrt(113))/(11-4*f0)
assert 0<rs<1-F
assert sp.simplify(two.subs({f:f0,r:rs})-L2)==0
for g,which in [(two,"second"),(one,"first")]:
    g=sp.factor(g.subs(f,f0))
    polynomial=sp.factor(sp.cancel((L2-g)*sp.denom(g)))
    P=sp.Poly(polynomial,r)
    assert sp.denom(g).subs(r,0)>0 and sp.discriminant(sp.denom(g),r)<0
    if which=="second":
        assert P.LC()>0 and sp.simplify(P.as_expr()-P.LC()*(r-rs)**2)==0
    else:
        assert all(c>0 for c in P.all_coeffs())
print("Second branch r =",sp.N(rs,18),"; maximal least loss =",sp.N(L2,18))
