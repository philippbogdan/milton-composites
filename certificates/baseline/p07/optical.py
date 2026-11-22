"""Exact optical data for the two absorption maximizers and the connected-phase obstruction."""
from pathlib import Path
import sys

from sympy import QQ, I, Matrix, Rational as Q, conjugate, expand_complex, im, re, simplify, sqrt


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from quadratic_sign import quadratic_sign


def exact(value):
    return simplify(expand_complex(value))


def coating(dim, core, coat, fraction):
    return coat + dim*fraction*coat*(core-coat)/(dim*coat+(1-fraction)*(core-coat))


p, q, f = -15+I, 1+I, Q(1, 4)
contrast = (p-q)/(p+q)
u = exact(f*contrast/(1-Q(15, 32)*contrast**2))
assert u == (7+4*I)/13 and exact(q*(1+u)/(1-u)) == 4*I

root = sqrt(17)
b = 832/(778+285*root)
assert quadratic_sign(b-f,17)>0 and quadratic_sign(1-b,17)>0
target = (-7+I*(51+10*root))/19
# The nested quotients are evaluated in the number field before testing equality.
field = QQ.algebraic_field(root, I)
pc, qc, fraction, outer, top = map(field.from_sympy, (p, q, f, b, target))
core = coating(3, qc, pc, field.one - fraction / outer)
assert coating(3, core, qc, outer) == top
t = (root-3)/40
assert simplify(200*t**2+30*t-1) == 0
for real_part in [-15, 1]:
    off = real_part+14*t
    blocks = [Matrix([[a, off],[off, real_part**2+1+c*t]])
              for a,c in [(1+t,-4),(1-2*t,2),(1,-2)]]
    assert simplify(blocks[0].det()-3*t*(real_part**2-1)) == 0
    assert simplify(blocks[1].det()) == 0 and quadratic_sign(blocks[1][0,0],17)>0
    assert quadratic_sign(blocks[2].det(),17)>0 and blocks[2][0,0] > 0
beta1 = (target-q)/(f*(p-q))
beta2 = (p-target)/((1-f)*(p-q))
x = -re(I*p*beta1-I*q*beta2)
y = re(I*beta1-I*beta2)
delta = im(target) - f*beta1*conjugate(beta1) - (1-f)*beta2*conjugate(beta2)
assert exact(57*x-302-110*root) == 0
assert exact(57*y-32-10*root) == 0
assert exact(delta-(2995+1060*root)/2166) == 0
assert exact(delta+f*(1-f)*t*(-x*x-28*x*y+4*y*y)) == 0
c = exact(3*(beta1-beta2))
s = 32+10*root
assert exact(c+(50+I*s)/19) == 0
assert exact(im(-q/(p-q)-1/c) - (Q(1,16)-19*s/(2500+s*s))) == 0
assert quadratic_sign(Q(1,16)-19*s/(2500+s*s),17) < 0
