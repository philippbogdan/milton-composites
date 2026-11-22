"""Rational finite-stiffness enclosures for the spatial six-normal laminate trees."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product

import sympy as sp

from finite_staircase_sections import shear_shift, shifted
from spatial_hexagon_cancellation import recipes
from spatial_four_tests import build_test
from planar_translation_vertices import inverse_shift


Q = sp.Rational
HALF = Q(1,2)
UNIT = 1 << 100
CONE = ((2,0,1),(1,1,1),(-1,1,1),(-2,0,1),(-1,-1,1),(1,-1,1))
EQUATOR = tuple((a,b,0) for a,b,_ in CONE)
COORD = ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))
METRIC = sp.diag(1,9,9,6,6,18)
INVERSE = METRIC.inv()
TRACE = sp.Matrix([1,3,3,0,0,0])
IDENTITY = INVERSE*TRACE


def phase(k, m):
    return k*TRACE*TRACE.T+2*m*(METRIC-TRACE*TRACE.T/3)


@lru_cache(maxsize=None)
def jump(normal):
    return sp.Matrix([[(int(i==a)*normal[j]+int(j==a)*normal[i])*HALF
                       for a in range(3)] for i,j in COORD])


def rounded(tensor, sign):
    """Enclose a symmetric matrix in Loewner order after rounding its entries."""
    approx = tensor.applyfunc(lambda x: Q(int((x*UNIT+HALF)//1), UNIT))
    return approx + Q(3*sign,UNIT)*sp.eye(6)


def layer(first, second, share, normal, sign):
    assert 0 <= share <= 1
    if share == 0:
        return second
    if share == 1:
        return first
    j = jump(normal)
    tractions = (first-second)*j
    acoustic = j.T*((1-share)*first+share*second)*j
    assert all(acoustic[:i,:i].det()>0 for i in (1,2,3))
    stiffness = (share*first+(1-share)*second
                 -share*(1-share)*tractions*acoustic.inv()*tractions.T)
    assert stiffness == stiffness.T
    return rounded(stiffness, sign)


def grain(core, matrix, sign, name="deep"):
    f, low, high = HALF, Q(1,5), Q(13,20)
    assert (low+2*high)/3 == f
    step = (1-high)/6
    rows = recipes()[name]

    def finish(density, increments, normals):
        stiffness = core
        rest = sp.S.One
        assert density+sum(increments) == 1
        for inc, normal in reversed(list(zip(increments, normals))):
            if inc:
                stiffness = layer(stiffness, matrix, (rest-inc)/rest, normal, sign)
                rest -= inc
        assert rest == density
        return stiffness

    def walk(index, c):
        row = rows[index]
        density = high + step*sum(c)
        if row[0] == "T":
            u,v = row[1:]
            p = (1+u,1+u+v,1+v,1-u,1-u-v,1-v)
            return finish(density, [step*(b-a) for a,b in zip(c,p)], CONE)
        j = row[1]
        def child(coord, next_row):
            return walk(next_row, c[:j]+(coord,)+c[j+1:])
        if row[0] == "P":
            _,_,b,i = row
            return layer(child(b,i), matrix, density/(density+step*(b-c[j])), CONE[j], sign)
        _,_,a,b,i,k = row
        return layer(child(a,i),child(b,k),Q(b-c[j],b-a),CONE[j],sign)

    bottom = finish(low, [(1-low)/6]*6, EQUATOR)
    top = walk(len(rows)-1,(0,)*6)
    return layer(bottom,top,Q(1,3),(0,0,1),sign)


def trials(lower, upper):
    # All actual grains lie between the two tensors. In a statistically isotropic
    # polycrystal the constant stress and strain trials enclose BOTH moduli.
    assert all(lower[:i,:i].det()>0 for i in range(1,7))
    compliance = lower.inv()
    reuss_k = 1/TRACE.dot(compliance*TRACE)
    voigt_k = IDENTITY.dot(upper*IDENTITY)/9
    reuss_m = 5/(2*(sp.trace(METRIC*compliance)-1/(3*reuss_k)))
    voigt_m = (sp.trace(INVERSE*upper)-3*voigt_k)/10
    return tuple(map(F,(reuss_k,voigt_k,reuss_m,voigt_m)))


@lru_cache(maxsize=1)
def rotations():
    # Written as S^{-1} R S for physical rotations R and S=diag(1,sqrt(3),sqrt(3)).
    d = sp.diag(1,3,3)
    maps = []
    for rotation in (
        sp.Matrix([[HALF,-3*HALF,0],[HALF,HALF,0],[0,0,1]]),
        sp.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
        sp.Matrix([[1,0,0],[0,Q(3,5),-Q(4,5)],[0,Q(4,5),Q(3,5)]]),
    ):
        assert rotation.T*d*rotation == d and rotation.det()==1
        columns = []
        for a,b in COORD:
            e = sp.zeros(3)
            e[a,b] = e[b,a] = 1
            result = rotation*e*rotation.T
            columns.append(sp.Matrix([result[i,j] for i,j in COORD]))
        change = sp.Matrix.hstack(*columns)
        assert change.T*METRIC*change == METRIC
        maps.append(change)
    return maps


def rotate_and_layer(tensor, sign, steps):
    normals = ((1,1,1),(2,0,1),(0,1,1),(1,0,0),(0,1,0),(0,0,1))
    for j in range(steps):
        change = rotations()[j%3]
        tensor = layer(tensor,change.T*tensor*change,HALF,normals[j%6],sign)
    return tensor


def bulk_crossing(phases, z, steps=0, grain_builder=grain):
    """Enclose the bulk of one actual composite at the midpoint laminate shear."""
    (k,m),(l,n) = phases
    f = F(1,2)
    ks = tuple(shifted(f,l,k,4*s/3) for s in (m,n))
    ms = tuple(shifted(f,n,m,shear_shift(3,*pair)) for pair in phases)
    target = (ms[0]+ms[1])/2
    kb, mb = ks[z], ms[z]
    matrix, core = (phase(*pair) for pair in (phases[z],phases[1-z]))
    tensors = [rotate_and_layer(grain_builder(core,matrix,sign),sign,steps) for sign in (-1,1)]
    a,b,c,e = trials(*tensors)
    # Isotropic sequential coating of the polycrystal with the matrix-laminate
    # composite. Invert its exact shear law for the unknown polycrystal fraction.
    shift = shear_shift(3,kb,mb)
    shares = [(target-mb)*(wx+shift)/((wx-mb)*(target+shift)) for wx in (c,e)]
    assert all(0 < w < 1 for w in shares) and (c-target)*(e-target)>0
    bulks = [shifted(w,wx,kb,4*mb/3) for w,wx in product(shares,(a,b))]
    return tuple((value-ks[0])/(ks[1]-ks[0]) for value in (min(bulks),max(bulks)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for slope,delta,cuts,coverage in (
        (-12,F(1,5000),(".4332567",".4332851",".5666759",".5667414"),".99929"),
        (-8,F(1,100),(".3871243",".3891520",".6084115",".6120110"),".9749"),
        (-8,F(1,20),(".4074907",".4165996",".5692210",".5880147"),".8454"),
    ):
        phases = ((F(1),F(1)),(1+slope*delta,1+delta))
        (k,m),(l,n) = phases
        f = F(1,2)
        ks = tuple(shifted(f,l,k,4*s/3) for s in (m,n))
        target = sum(shifted(f,n,m,shear_shift(3,*pair)) for pair in phases)/2
        y = inverse_shift(f,n,m,target)
        t0,t1,t2,t3 = map(F,cuts)
        left = bulk_crossing(phases,0,12)
        right = bulk_crossing(phases,1,12)
        assert t0 < left[0] <= left[1] < t1 < t2 < right[0] <= right[1] < t3
        for tag,t in (("E",t0),("S",t3)):
            x = inverse_shift(f,l,k,ks[0]+t*(ks[1]-ks[0]))
            assert not build_test(tag,*phases).accepts(x,y)
        assert (t2-t1)/(t3-t0) > F(coverage)
        if slope == -12:
            assert t1 < F(13,30) < F(17,30) < t2
        if delta == F(1,100):
            position = F(39,100)
            assert t1 < position < t2
            assert ks[0]+position*(ks[1]-ks[0]) == F(71362617,74390000)
            assert target == F(10980815421,10926324200)
        print("Phases", phases, "midpoint shear", target, "normalized bulk cuts", cuts, flush=True)
