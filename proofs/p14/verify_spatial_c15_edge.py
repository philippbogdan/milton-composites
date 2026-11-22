"""Exact C15 Voronoi flags and continuum angular energy at the spatial bulk edge."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,permutations,product
from math import lcm

import numpy as np

from verify_dilute_matrix_duals import det,dot,squared,sub,vertices
from verify_spatial_a15_edge import canonical


SHIFTS=((0,0,0),(0,4,4),(4,0,4),(4,4,0))
BASIS=((0,0,0),(2,2,2),(5,5,5),(5,7,7),(7,5,7),(7,7,5))
SITES={tuple((x+y-1)%8 for x,y in zip(v,t)) for v in BASIS for t in SHIFTS}


@lru_cache(maxsize=1)
def geometry():
    """Construct every orthogonal flag and verify the C15 space group and cubic period."""
    for signs in product((-1,1),repeat=3):
        odd=[i for i in range(3) if signs[i]!=signs[(i+1)%3] and signs[i]!=signs[(i+2)%3]]
        shift=[2*int(bool(odd) and i!=odd[0]) for i in range(3)]
        for perm in permutations(range(3)):
            assert {tuple((signs[i]*p[perm[i]]+shift[i])%8 for i in range(3)) for p in SITES}==SITES
    flags=[]
    counts=Counter()
    edges=Counter()
    # It suffices to enumerate six sites up to the four translations.
    for base in BASIS:
        origin=tuple((x-1)%8 for x in base)
        neighbors={tuple(x+8*i-y for x,i,y in zip(p,h,origin))
                   for p in SITES for h in product(range(-2,3),repeat=3)}
        candidates={v for v in neighbors if 0<squared(v)<=14}
        corners=vertices(candidates)
        assert max(map(squared,corners))==Q(97,24)
        relevant={v for v in neighbors if 0<squared(v)<=Q(97,6)}
        # Translates outside the enumeration have a coordinate of modulus >=17.
        incident={}
        for x in corners:
            assert all(2*dot(x,v)<=squared(v) for v in relevant)
            incident[x]={v for v in relevant if 2*dot(x,v)==squared(v)}
            a,b,c=sorted(incident[x])
            bary=[Q(z,det(a,b,c)) for z in (det(x,b,c),det(a,x,c),det(a,b,x))]
            assert min(bary)>0 and sum(bary)<1
            for a,b in permutations(incident[x],2):
                aa,ab,bb=squared(a),dot(a,b),squared(b)
                denom=2*(aa*bb-ab*ab)
                u,v=Q(bb*(aa-ab),denom),Q(aa*(bb-ab),denom)
                assert min(u,v)>0 and u+v<1
                centres=((0,0,0),tuple(Q(t,2) for t in a),tuple(u*t+v*w for t,w in zip(a,b)),x)
                axes=[sub(t,w) for t,w in zip(centres[1:],centres)]
                assert all(dot(i,j)==0 for i,j in combinations(axes,2))
                flags.append(tuple(tuple(Q(t+o,8) for t,o in zip(pos,origin)) for pos in centres))
        counts[len(corners)]+=4
        for x,y in combinations(corners,2):
            shared=incident[x]&incident[y]
            if len(shared)>=2:
                a,b=sorted(shared)
                key=(tuple(sorted((squared(a),squared(b),squared(sub(a,b))))),squared(sub(x,y)))
                edges[key]+=4
    assert counts=={20:16,28:8}
    assert 4*len(flags)==3264
    scale=lcm(*(v.denominator for flag in flags for point in flag for v in point))
    shift=np.array(SHIFTS,dtype=np.int64)*(scale//8)
    def key(flag):
        return min(canonical(flag+t,scale) for t in shift)
    unique={}
    for flag in flags:
        pts=np.array([[int(v*scale) for v in p] for p in flag],dtype=np.int64)
        unique[key(pts)]=pts
    assert len(unique)==816
    selected=[]
    for k,pts in unique.items():
        other=key(-pts)
        assert other in unique and k!=other
        if k<other:
            axes=np.diff(pts,axis=0)
            volume=8*abs(int(axes[0]@np.cross(axes[1],axes[2])))
            selected.append((pts,volume))
    assert len(selected)==408 and sum(v for _,v in selected)==6*scale**3
    return scale,selected,edges



def dilute_coefficient():
    """Exact edge-length and spin sums, in one conventional cubic period."""
    import sympy as sp
    _,_,edges=geometry()
    assert edges=={((11,11,12),Q(25,24)):288,((8,11,11),Q(361,200)):288,
                   ((8,11,11),Q(49,18)):144,((8,8,8),Q(243,100)):96}
    weighted_area=weighted_energy=0
    for (sides,length2),incidences in edges.items():
        a,b,c=[sp.Rational(i,64) for i in sides]
        area2=(2*(a*b+a*c+b*c)-a*a-b*b-c*c)/16
        lengths=sp.Rational(incidences,3)*sp.sqrt(sp.Rational(length2))/8
        weighted_area+=lengths*sp.sqrt(area2)
        weighted_energy+=lengths*256*area2**2/(a*b*c)
    assert sp.simplify(weighted_area-3)==0
    coeff=7*(3267*sp.sqrt(3)+6400*sp.sqrt(6)+19872*sp.sqrt(2))/(46464*sp.pi)
    assert sp.simplify(35*weighted_energy/(288*sp.pi)-coeff)==0
    return coeff


if __name__=="__main__":
    print("C15 finite flags, scale and dilute coefficient",len(geometry()[1]),geometry()[0],dilute_coefficient())
