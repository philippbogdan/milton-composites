"""Check the exact separately affine polynomial and leaf identities of the five-band proof."""
import sympy as s

x, y, z, m = s.symbols("X Y Z M")
k = s.Rational(3, 7)
total = x+y+z+m
r0 = y-3*z+3
r1 = y+3*z-6+k*m
p = s.expand(r0*r1-2*r0*(total-14)+(total+11)*r1-k*m*(total-14))
q = s.expand(m*(r1-k*(total-14)))
for poly in (p,q):
    assert all(s.diff(poly,var,2)==0 for var in (x,y,z,m))
    assert poly.subs({x:0,y:0,z:0})==0
assert s.expand(s.diff(p,x) - (-y+9*z-12))==0
assert s.expand(s.diff(p+q,y) - (-x+8*z+24))==0
assert s.expand(s.diff(p-3*q,z) - (9*x+8*y-36))==0
for val,expected in [
    (-11,(r0*(r1+50)+25*k*m,m*(r1+25*k))),
    (14,(r1*(r0+25),m*r1)),
]:
    for actual,wanted in zip((p,q),expected):
        assert s.expand((actual-wanted).subs(x,val-y-z-m))==0
f=s.symbols("f",positive=True)
theta=25*f/14
assert s.expand(1-14*theta/25)==1-f
assert 1-14*s.Rational(25,28)/25==s.Rational(1,2)
print("Five-band area, polynomial, slope and terminal identities passed.")
