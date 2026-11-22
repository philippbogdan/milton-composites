"""Spatial mixed-minor identity, heat-martingale estimates and finite shear exclusions."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

import sympy as sp

from finite_staircase_sections import elastic, gaussian_sums, moment_data
from verify_bounds import LOADS


def identity():
    x,y,t = sp.symbols("x y t")
    q = sp.diag(x,y,-x-y)
    eye = sp.eye(3)

    @lru_cache(maxsize=None)
    def component(a,b,c):
        if c < 2:
            return sp.Symbol(f"u{a}{b}{c}")
        return -component(a+2,b,c-2)-component(a,b+2,c-2)

    indices = tuple(product(range(3),repeat=4))
    U = {s:component(*(s.count(i) for i in range(3))) for s in indices}
    norm = sum(v*v for v in U.values())
    uqq = sum(U[i,i,j,j]*q[i,i]*q[j,j] for i,j in product(range(3),repeat=2))
    quu = sum(q[s[0],s[0]]*U[s]**2 for s in indices)
    actual = 0
    for F in LOADS:
        UF = sp.Matrix(3,3,lambda i,j:sum(U[i,j,k,l]*F[k,l]
                           for k,l in product(range(3),repeat=2)))
        block = 2*t*F/15+(eye*(q*F).trace()+2*(q*F+F*q))/7+UF
        actual += ((t*eye/3+q)*block.cofactor_matrix()).trace()/(F*F).trace()
    expected = (-2*t**3/135+13*t*(q*q).trace()/105-t*norm/6
                -34*q.det()/49-uqq/7+quu)
    assert sp.expand(actual-expected) == 0
    f = sp.symbols("f")
    assert Q(13,105)-Q(34,49*6) == Q(2,245)
    discrepancy = (-2*f/135-4*f*(1-f)/105
                   -Q(34,49)*(f**3-f)/27+2*f**3/135)
    assert sp.factor(discrepancy+4*f*(1-f)*(5-2*f)/735) == 0


def root_up(x,degree=2):
    """A rational upper enclosure from an exact integer root."""
    unit = 10**10
    n = int(x*unit**degree)
    return Q(int(sp.integer_nthroot(n,degree)[0])+1,unit)


def moments(half):
    # In the uniform estimate the top endpoint of t=(1/2-V)/6 is worst.
    t = Q(1,24) if half else Q(1,12)
    a,b = Q(5,12)-5*t/3,4*root_up(2*t/3)
    r = (b+root_up(b*b+4*a))/2
    ratio = r*r
    for j in range(4,21,2):
        alpha = Q(j*(2*j+1),6)
        if j in (4,20):
            cap = {4:Q("1.574") if half else Q("1.700"),
                   20:Q("7.46") if half else Q("7.58")}[j]
            assert alpha*ratio < cap**j
        step = (j*root_up(Q(2,3))+root_up(2*Q(j*j,3)+alpha))/2
        ratio *= step**2
    u = root_up(Q(8))*Q(22,49)*(1+root_up(Q(2)))**2
    assert u < Q("7.41") and u**4/4 < Q("5.24")**4


def majorant(z,e,half):
    h,g,w = map(Q,("1.574","7.46","5.24") if half else ("1.700","7.58","7.41"))
    a,b,linear,quadratic = map(Q,(".817",".479",".103",".472"))
    assert a*a > Q(2,3) and b*b > Q(8,35)
    assert (7*linear)**2 > Q(18,35) and quadratic**2 > Q(2,9)
    v = b*root_up(e)
    return (Q(4,735)*z+v*v/6+linear*h*h*v
            +quadratic*g*root_up(v**9*w,5)
            +a*(linear*h*w+quadratic*w*w)*root_up(z))



@lru_cache(maxsize=24)
def localized_moments(V, order):
    """Fourth and higher martingale moments at this fraction; V=0 gives uniform caps."""
    t = (Q(1,2)-V)/6
    a,b = Q(5,12)-5*t/3,4*root_up(2*t/3)
    ratio = ((b+root_up(b*b+4*a))/2)**2
    fourth = root_up(6*ratio,4)
    for j in range(4,order,2):
        alpha = Q(j*(2*j+1),6)
        ratio *= ((j*root_up(Q(2,3))+root_up(2*Q(j*j,3)+alpha))/2)**2
    higher = root_up(Q(order*(2*order+1),6)*ratio,order)
    # The first directional Hilbert transform of an indicator has fourth
    # moment V(1+V). At V=0 this call requests a uniform cap over fractions.
    u = root_up(Q(8))*Q(22,49)*(1+root_up(Q(2)))*root_up(1+(V or Q(1,4)),4)
    return fourth,higher,u


def slice_majorant(f,z,e,order):
    """The sharp real-matrix contraction in the mixed determinant inequality."""
    h,g,w = localized_moments(f*(1-f),order)
    a,v = root_up(Q(2,3)),root_up(8*e/35)
    linear,quadratic = root_up(Q(18,35))/7,root_up(Q(1,6))
    power = order//4
    assert order == 4*power
    return (Q(4,735)*z+v*v/6+linear*h*h*v
            +quadratic*g*root_up(v**(2*power-1)*w,power)
            +a*(linear*h*w+quadratic*w*w)*root_up(z))


def slice_exclusions():
    x,y=sp.symbols('x y')
    a=sp.diag(x,y,-x-y)
    assert sp.expand(sp.trace(a**4)-sp.trace(a*a)**2/2) == 0
    # Equality for the full four-tensor Re[(e1+i e2)^4].
    v=(1,sp.I,0)
    slices=[sp.Matrix(3,3,lambda i,j:sp.re(v[i]*v[j]*v[k]*v[l]))
            for k,l in product(range(3),repeat=2)]
    m=sum((a*a for a in slices),sp.zeros(3))
    assert sp.trace((m-sp.trace(m)*sp.eye(3)/3)**2) == sp.trace(m)**2/6
    for f,z,cap,j in [(Q(1,2),Q(0),Q('.99364'),20),
                      (Q(1),Q(0),Q('.99637'),24),
                      (Q(99,100),Q(0),Q('.99632'),24)]:
        assert slice_majorant(f,z,1-cap,j) < 4*(5-2*f)/735
    for f,cap,j in [(Q(1,2),Q('.99365'),20),(Q(1),Q('.99638'),24)]:
        assert slice_majorant(f,Q(1,10**13),1-cap,j) < 4*(5-2*f)/735

def exclusions():
    for half in (False,True):
        moments(half)
    assert majorant(Q(1,10**9),Q(11,2000),True) < Q(16,735)
    assert majorant(Q(1,10**8),Q(1,200),True) < Q(16,735)
    assert majorant(Q(1,10**10),Q(3,1000),False) < Q(12,735)
    assert majorant(Q(5,10**7),Q(5,10**7),False) < Q(12,735)
    z = 1-Q(11,2000)
    for m,n,expected in [(Q(1),Q(2),Q(372381,265384)),
                          (Q(2),Q(1),Q(1490493,1050911))]:
        data = moment_data(m,m,Q(1,2),z,3)
        node = gaussian_sums(*data)[0 if n>m else 1]
        assert elastic(m,n,Q(1,2),*data[:2],node) == expected
    a = Q(1,100000)
    for total,product,gap in [(Q(247,245),Q(8,49),Q(22,10**6)),
                              (Q(243,245),Q(38,245),Q(24,10**6))]:
        c = (1-a)/(1+total+product)**2
        assert c*Q(256,8575)*(1-z)-Q(11,10)*a > gap


if __name__ == "__main__":
    identity()
    exclusions()
    slice_exclusions()
    print("Spatial invariant, all moment constants and finite shear gaps verified.")
