"""Exact Kelvin contractions for the orders of the two Hill bulk side widths."""

import itertools
from fractions import Fraction

import numpy as np
import sympy as sp

from hill_shear_slices import D, J, TRACE, kelvin
from rank_one_sides import AXES, endpoint, wave
from weak_dimension import shear_block


def symmetric_product(left, right):
    return left*right.T+right*left.T


def perturbation(q, t):
    v = kelvin(q)
    return TRACE*v.T+v*TRACE.T+t*shear_block(q)


def green(p, d):
    norm = p.dot(p)
    lift = wave(p)
    normal_strain = kelvin(p*p.T)
    return 2*lift*lift.T/norm+(d-2)*normal_strain*normal_strain.T/norm**2


def check_equal(observed, expected, identity):
    if observed != expected:
        raise ArithmeticError(f"{identity}: obtained {observed}, expected {expected}")


def check_inner_rotation():
    r, t = sp.symbols("r t", positive=True)
    d = 3/(r+2)
    x, y, v = AXES
    p = perturbation(x*x.T-y*y.T,t)
    a = perturbation(y*y.T-v*v.T,t)
    u = perturbation(symmetric_product(y,v),t)
    expected = ((2*t-3)**2*(2*(r+1)*t+3)/(3*(r+2)**2), -(t+3)**3/(6*(r+2)**2))
    for (n1,n1_rotated,n2), polynomial in zip(((x,x,v),(y+v,v,x+y)), expected):
        k = a*green(n1,d)*a-u*green(n1_rotated,d)*u
        entry = green(n2,d)*p+green(n1,d)*a/2
        check_equal(sp.factor(sp.trace(D*k*entry)-polynomial), 0, "(101) layer coefficient")

    # The noncommuting three Voigt jumps at t=3/2.
    w = (x+y+v)/sp.sqrt(3)
    entry = sp.zeros(6)
    for left, right in ((x,y),(y,w),(w,x)):
        q = left*left.T-right*right.T
        entry += green(left.cross(right),d)*perturbation(q,sp.Rational(3,2))
    diagonal, shear = kelvin(x*x.T-y*y.T)/sp.sqrt(2), kelvin(symmetric_product(x,y))/sp.sqrt(2)
    check_equal(sp.factor(sp.trace(symmetric_product(diagonal,shear)*entry)), -1, "three Voigt jumps")


def check_periodic_comparison():
    r = sp.symbols("r", positive=True)
    d, t = 3/(r+2), -3/(2*(r+1))
    x, y, v = AXES
    c = sp.Rational(1,2)
    q1, q2, q3 = v*v.T-y*y.T, symmetric_product(x,v), symmetric_product(x-y,v)
    f1, f2, f3 = (perturbation(q,t) for q in (q1,q2,q3))
    fields = [(green(n,d)*f*D).applyfunc(sp.factor)
              for n,f in ((x,f1),(y,f2),(x+y,f3))]
    total = 0
    for i in (-1,1):
        tilted = (green(c*i*x+(1+c*i)*y,d)*(f2+c*i*f3)*D).applyfunc(sp.factor)
        for j,k in itertools.product((-1,1), repeat=2):
            activity = i*f1+j*f2+k*f3
            periodic = i*fields[0]+j*fields[1]+k*fields[2]
            layers = i*fields[0]+j*tilted+(k-c*i*j)*fields[2]
            gap = (periodic-layers).applyfunc(sp.factor)
            check_equal((D*(gap+gap.T)*D).applyfunc(sp.factor), sp.zeros(6), "local cubic cross term")
            # Factor the difference of the two energies using symmetry of the local stiffness.
            difference = sp.trace(gap.T*activity*(periodic+layers))
            total += (1+c*i*j*k)*sp.factor(difference)/40
    check_equal(sp.factor(total+27/(40*(r+1)**3)), 0, "(102) periodic and layer energies")


def check_compatible_identity():
    # Each of the two slopes enters with degree at most four after the
    # three squared normal lengths clear the denominators in (103).
    eye = np.eye(3,dtype=object)
    x, y, v = eye
    def strain(left, right):
        return np.outer(left,right)+np.outer(right,left)

    loads = [np.diag([1,-1,0]), np.diag([1,1,-2]), strain(y,v), strain(v,x), strain(x,y)]
    weights = [3,1,3,3,3]   # Six times the reciprocal squared load norms.

    def mixed_mode(p, odd):
        w = v if odd else np.array([-p[1], p[0], 0])
        norm = p@p
        director = strain(p,w)
        responses = []
        for e in loads:
            tangent = (norm*np.trace(e)-p@e@p)*w - norm*(e@w) + p*(p@e@w)
            responses.append(3*strain(p,tangent))
        return director, norm, responses

    slopes = range(-2,3)
    modes = {(s,odd):mixed_mode(x+s*y,odd) for s in slopes for odd in (False,True)}
    count = 0
    for u,vv in itertools.product(slopes, repeat=2):
        for polarizations in itertools.product((False,True), repeat=3):
            triple = [modes[s,o] for s,o in zip((0,u,vv),polarizations)]
            dirs, norms, responses = zip(*triple)
            observed = 0
            for i,j,k in itertools.permutations(range(3)):
                q = norms[j]*dirs[j]
                for weight, left, right in zip(weights,responses[i],responses[k]):
                    stress = 3*(np.trace(right)*q+np.sum(q*right)*eye-q@right-right@q)
                    observed += weight*np.sum(left*stress)
            expected = 324*np.prod(norms)*np.trace(dirs[0]@dirs[1]@dirs[2])
            check_equal(observed, expected, f"(103) at slopes {(u,vv)} and polarizations {polarizations}")
            count += 1
    return count


def check_quartic_preparation():
    r = sp.symbols("r", positive=True)
    x,y,_ = AXES
    f = perturbation(x*x.T-y*y.T,-3)
    loss = f*green(x+y,3/(r+2))*f
    off = sp.diag(0,0,0,1,1,1)
    check_equal(sp.factor(sp.trace((D-off)*loss)/2), 6, "(105) diagonal shear loss")
    check_equal(sp.factor(sp.trace(off*loss)/3), 3, "(105) off-diagonal shear loss")


def finite_example():
    material = J+D+perturbation(sp.diag(-1,-1,2),-3)/100
    low = 1/TRACE.dot(material.inv()*TRACE)
    check_equal(low, sp.Rational(4691,14100), "example Reuss bulk")
    for bulk,voigt,reference in ((sp.Rational(1,3),True,(498922331502,498924491378)),
                                 (low,False,(499374561881,499374563441))):
        response = endpoint(material,bulk,voigt)
        lo,hi = map(Fraction,response["attained_inner_shear_interval"])
        rounded = (sp.ceiling(10**12*lo),sp.floor(10**12*hi))
        check_equal(rounded, reference, "finite shear interval rounded inward")
        print(f"Bulk {bulk}, attained shear [{rounded[0]}/10^12, {rounded[1]}/10^12]")


if __name__ == "__main__":
    check_inner_rotation()
    check_periodic_comparison()
    count = check_compatible_identity()
    check_quartic_preparation()
    print(f"Verified (101), (102), (103) on {count} exact polynomial grid cases, and (105)'s preparation.")
    finite_example()
