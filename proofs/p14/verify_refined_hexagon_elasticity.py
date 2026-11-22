"""Rigorous finite stiffness of the quarter-step spatial tree using integer rounding."""

from fractions import Fraction as F
from functools import lru_cache

import numpy as np
import sympy as sp

from spatial_hexagon_cancellation import refined_recipe
from verify_spatial_hexagon_elasticity import (CONE, EQUATOR, UNIT, bulk_crossing, jump,
                                              layer, phase, rounded)


@lru_cache(maxsize=None)
def double_jump(normal):
    return np.array((2*jump(normal)).tolist(),dtype=object).astype(int).astype(object)


def integer_tensor(material,sign):
    return np.array([[int(x*UNIT) for x in row]
                     for row in rounded(material,sign).tolist()],dtype=object)


def physical_tensor(array):
    return sp.Matrix(array.tolist())/UNIT


def adjugate(acoustic):
    (a,b,c),(_,d,e),(_,_,f)=acoustic
    aa,bb,cc=d*f-e*e, a*f-c*c, a*d-b*b
    ab,ac,bc=c*e-b*f, b*e-c*d, b*c-a*e
    det=a*aa+b*ab+c*ac
    assert a>0 and cc>0 and det>0
    return np.array([[aa,ab,ac],[ab,bb,bc],[ac,bc,cc]],dtype=object),det


def fixed_point_layer(first,second,share,normal,sign):
    """Both input tensors and the result use units of 2^-100 in the scaled coordinates."""
    if share==0:
        return second
    if share==1:
        return first
    p,q=share.as_integer_ratio()
    p,q=int(p),int(q)
    assert 0<p<q
    j=double_jump(normal)
    traction=(first-second)@j
    kernel=j.T@((q-p)*first+p*second)@j
    inverse_numerator,det=adjugate(kernel)
    numerator=(p*first+(q-p)*second)*det-p*(q-p)*(traction@inverse_numerator@traction.T)
    denominator=q*det
    result=(2*numerator+denominator)//(2*denominator)
    for i in range(6):
        result[i,i]+=3*sign
    return result


def refined_grain(core,matrix,sign):
    """Evaluate in the original frame, with shared finishing coatings cached."""
    recipe=refined_recipe()
    unit,rows=recipe["units"],recipe["rows"]
    core,matrix=integer_tensor(core,sign),integer_tensor(matrix,sign)
    h=F(13,20)
    step=(1-h)/(6*unit)
    frames=[tuple((k+s*j)%6 for j in range(6)) for k in range(6) for s in (1,-1)]

    @lru_cache(maxsize=None)
    def finish(increments):
        if not increments:
            return core
        child=finish(increments[1:])
        inc=increments[0]
        if inc==0:
            return child
        before=1-step*sum(increments[1:])
        return fixed_point_layer(child,matrix,1-inc*step/before,CONE[6-len(increments)],sign)

    @lru_cache(maxsize=None)
    def walk(index,state):
        rho=h+step*sum(state)
        frame=min(frames,key=lambda p:tuple(state[j] for j in p))
        tag,*args=rows[index]
        if tag=="T":
            u,v=args
            final=(unit+u,unit+u+v,unit+v,unit-u,unit-u-v,unit-v)
            increments=[0]*6
            for j,value in zip(frame,final):
                increments[j]=value-state[j]
            assert min(increments)>=0 and rho+step*sum(increments)==1
            return finish(tuple(increments))
        j=frame[args[0]]
        def child(value,row):
            assert row<index
            return walk(row,state[:j]+(value,)+state[j+1:])
        if tag=="P":
            _,b,row=args
            return fixed_point_layer(child(b,row),matrix,rho/(rho+step*(b-state[j])),CONE[j],sign)
        _,a,b,left,right=args
        assert a<state[j]<b
        return fixed_point_layer(child(a,left),child(b,right),F(b-state[j],b-a),CONE[j],sign)

    lower=core
    low=F(1,5)
    inc=(1-low)/6
    for i in reversed(range(6)):
        rest=1-(5-i)*inc
        lower=fixed_point_layer(lower,matrix,1-inc/rest,EQUATOR[i],sign)
    upper=walk(len(rows)-1,(0,)*6)
    grain=fixed_point_layer(lower,upper,F(1,3),(0,0,1),sign)
    return physical_tensor(grain)


def compare_layers():
    left,right=phase(sp.Rational(11,9),sp.Rational(7,6)),phase(sp.S.One,sp.S.One)
    for sign in (-1,1):
        lo,hi=integer_tensor(left,sign),integer_tensor(right,sign)
        share,normal=F(3,7),CONE[1]
        actual=fixed_point_layer(lo,hi,share,normal,sign)
        expected=layer(physical_tensor(lo),physical_tensor(hi),sp.Rational(share),normal,sign)
        assert physical_tensor(actual)==expected


def sections():
    # Each interior cut includes an actual bulk at the exact midpoint shear.
    # The exterior cuts were checked directly against E and S in the two
    # companion angular and finite-stiffness verifiers.
    for slope,delta,outside_left,left,right,outside_right in (
        (-13,F(1,20000),".4397884",".43979491",".56019568",".5602117"),
        (-12,F(1,5000), ".4332567",".43328511",".56667600",".5667414"),
        (-8,F(1,100),   ".3871243",".38915536",".60841540",".6120110"),
        (-8,F(1,20),    ".4074907",".41661365",".56924410",".5880147"),
    ):
        phases=((F(1),F(1)),(1+slope*delta,1+delta))
        lo=bulk_crossing(phases,0,12,refined_grain)
        hi=bulk_crossing(phases,1,12,refined_grain)
        a,b,c,d=map(F,(outside_left,left,right,outside_right))
        assert a<lo[0]<=lo[1]<b<c<hi[0]<=hi[1]<d
        if slope==-13:
            assert (c-b)/(d-a)>F(".99981")
        print("Finite refined tree",slope,delta,"normalized inside cuts",left,right,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    compare_layers()
    sections()
