"""Rational certificates for rotation-invariant six-field bounds in space."""

from functools import lru_cache

import sympy as sp

from verify_bounds import (
    LOADS, TENSORS, WEIGHTS, inner, phase_energy, scalar_embedding,
    smallest_positive_pivot, translation_maps,
)


def gram_forms(maps):
    return [a.T@b if i==j else a.T@b+b.T@a
            for i,a in enumerate(maps) for j,b in enumerate(maps) if j>=i]


@lru_cache(maxsize=1)
def invariant_forms():
    tensor_maps = [translation_maps(*args)[0] for args in ((1,0,0),(0,1,0),(0,0,1))]
    _,scalar = translation_maps(0,0,0)
    forms = gram_forms([scalar.row(0),scalar.row(1)])+gram_forms(tensor_maps)
    skew = sp.zeros(9,36)
    dev_rows = {}
    for i,d in enumerate(LOADS):
        for j,e in enumerate(LOADS):
            row = sp.zeros(1,36)
            for col,s in enumerate(TENSORS):
                row[6+6*j+col] = inner(d,s)
            dev_rows[i,j] = row
        for col,s in enumerate(TENSORS):
            skew[:,6+6*i+col]=WEIGHTS[i]*(d*s-s*d).reshape(9,1)
    asym,total = sp.zeros(36),sp.zeros(36)
    for (i,j),row in dev_rows.items():
        w=WEIGHTS[i]*WEIGHTS[j]
        total+=w*row.T*row
        if i<j:
            diff=row-dev_rows[j,i]
            asym+=w*diff.T*diff
    return tuple(forms+[skew.T*skew,asym,total])


def phase_and_wave(test,k,m):
    strain,stress = (2,4,5),(0,1,3)
    first_strain,rest_strain = test in ("U","E"),test in ("L","E")
    first = phase_energy(k,m,first_strain)
    rest = phase_energy(k,m,not rest_strain)
    indices=list(strain if first_strain else stress)
    indices += [6+6*j+i for j in range(5) for i in (strain if rest_strain else stress)]
    return sp.diag(first[:6,:6],rest[6:,6:]),indices


def certificate(test,phases,coefficients,load,bulk_shift):
    """Return a necessary rational shear shift and the three positive LDL pivots."""
    if test not in ("U","L","E","S") or len(coefficients)!=12:
        raise ValueError("Require one of the four tests and twelve coefficients.")
    t=sum((sp.Rational(v)*b for v,b in zip(coefficients,invariant_forms())),sp.zeros(36))
    pivots=[]
    for k,m in phases:
        material,indices=phase_and_wave(test,sp.Rational(k),sp.Rational(m))
        pivots.append(smallest_positive_pivot(material-t))
    pivots.append(smallest_positive_pivot(t.extract(indices,indices)))
    r,X=map(sp.Rational,(load,bulk_shift))
    vec=scalar_embedding()*sp.Matrix([r,1])
    first=X if test in ("U","E") else 1/(9*X)
    z=-(vec.T*t*vec)[0]-r*r*first
    if z<=0:
        raise ValueError("The chosen load gives no positive shift comparison.")
    return (1/(10*z) if test in ("U","S") else 5*z/2),pivots


EXAMPLES = {
    "U": ("29/265", [3870487,-2369664,-916113,10639118,157433,-6144895,
                      374086,730382,-1946785,-261750,-270458,2499996]),
    "L": ("328/225", [64550,-1004923,-7086283,896883,-1682253,-5473123,
                       909537,9034772,-14213879,-3820248,-2,19999965]),
}

SAME_FIELD_EXAMPLES = {
    "E": ("217/305",[-647114729,-535666035,-446692393,1794076723,826973311,-17566997,
                      -982706760,440943452,-208854140,-61356824,-244,1999999435]),
    "S": ("724/501",[-28303834,-73787169,-74234448,389981707,87497321,17968111,
                      -47752839,37103587,-98744204,-22561918,-62673877,454545314]),
}


def positive_on_interval(form,variable,left,right):
    num,den=sp.fraction(sp.cancel(form))
    sign=None
    for term in (num,den):
        p=sp.Poly(term,variable)
        transformed=sum(v*(left+right*variable)**j*(1+variable)**(p.degree()-j)
                        for (j,),v in p.terms())
        coefficients=sp.Poly(transformed,variable).all_coeffs()
        if sign is None:
            sign=sp.sign(coefficients[0])
        assert all(sign*c>0 for c in coefficients)


def check_unordered():
    from finite_staircase_sections import attainable_interval
    Q=sp.Rational
    X=Q(16,9)
    shifts={}
    for test,(load,nums) in EXAMPLES.items():
        shifts[test],_ = certificate(test,((2,1),(1,2)),[Q(i,10**7) for i in nums],load,X)
    assert shifts=={"U":Q(316012500000,213467114731),"L":Q(1535903459,1350000000)}
    h=lambda y: Q(3,2)-1/(4*(Q(3,2)+y))
    assert h(shifts["L"])==Q(10007710377,7121806918)
    assert h(shifts["U"])==Q(1801905958924,1272426344193)
    assert h(Q(831,739))==Q(5449,3879) and h(Q(1383,916))==Q(7813,5514)
    inner=attainable_interval(3,(2,1),(1,2),"1/2","84/59")
    assert inner[0]<Q("1.40913934") and inner[1]>Q("1.41441391")

    x=sp.symbols("x")
    lu,ru=map(Q,(EXAMPLES["L"][0],EXAMPLES["U"][0]))
    cU=1/(10*shifts["U"])+ru**2*X
    cL=2*shifts["L"]/5+lu**2/(9*X)
    upper=1/(10*(cU-ru**2*x))
    lower=5*(cL-lu**2/(9*x))/2
    z=x*3/4-1
    w=2-8/(3*x)
    classical_lower=(4*z+91)/(84+z-20*z*z)
    classical_upper=(15*w*w-31*w-334)/(2*(19*w-124))
    for gap in (upper,lower,lower-classical_lower,classical_upper-upper):
        positive_on_interval(gap,x,Q(8,5),2)
    print("Two unordered spatial translation certificates, all pivots and continuum comparison verified.")


def check_equal_field_types():
    from finite_staircase_sections import attainable_interval
    Q=sp.Rational
    phases=((1,Q(11,10)),(3,1))
    shifts={}
    for test,(load,nums) in SAME_FIELD_EXAMPLES.items():
        shifts[test],_=certificate(test,phases,[Q(v,10**9) for v in nums],load,Q(7,5))
    h=lambda y: 1/(Q(2,5)/(Q(11,10)+y)+Q(3,5)/(1+y))-y
    assert shifts=={"E":Q(39797068897481,37210000000000),
                    "S":Q(3953265750000000,3556086949297789)}
    assert h(shifts["E"])==Q(685999597111502,660330574145675)
    assert h(shifts["S"])==Q(401154601211378395,386135895812782817)
    lo,hi=attainable_interval(3,*phases,"2/5","19/10")
    assert Q("1.03886680")<h(shifts["E"])<lo<Q("1.03887917")
    assert Q("1.03889092")<hi<h(shifts["S"])<Q("1.03889923")
    t=sp.symbols("t")
    X=Q(4,3)*(1+t/10)
    e,s=Q(SAME_FIELD_EXAMPLES["E"][0]),Q(SAME_FIELD_EXAMPLES["S"][0])
    lower=shifts["E"]+5*e**2*(Q(7,5)-X)/2
    upper=1/(1/shifts["S"]+10*s**2*(Q(5,7)-1/X)/9)
    z=11*t/(10+t)
    old_lower=(1088*z+2695)/(2*(1155+821*z-80*z*z))
    old_upper=(13250-6247*t-150*t*t)/(20*(545-209*t))
    for expr in (lower,upper,lower-old_lower,old_upper-upper):
        positive_on_interval(expr,t,Q(1,15),Q(7,8))
    print("Six strains and six stresses give certified tighter spatial bounds at K=19/10.")


if __name__=="__main__":
    check_unordered()
    check_equal_field_types()
