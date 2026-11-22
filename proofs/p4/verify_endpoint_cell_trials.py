"""Certified insulating-endpoint trial currents for equal-volume periodic cubic cells."""

from collections import deque
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product

import numpy as np


def rounded_cell(n,power):
    """Fill cubic voxel orbits, with a minimal change near the volume cutoff."""
    if n%4:
        raise ValueError("The trial family uses a side length divisible by four.")
    m=n//2
    groups=[]
    for key in combinations_with_replacement(range(m),3):
        cost=sum(((2*i+1)/n)**power for i in key)
        groups.append((cost,key,len(set(permutations(key)))))
    groups.sort()
    target=m**3//2
    partial=np.cumsum([g[2] for g in groups])
    cutoff=int(np.searchsorted(partial,target))
    for width in (8,16,32,64,len(groups)):
        low,high=max(0,cutoff-width),min(len(groups),cutoff+width+1)
        fixed=0 if low==0 else int(partial[low-1])
        need=target-fixed
        options={0:(0,())}
        for index in range(low,high):
            cost,key,size=groups[index]
            for count,(total,old) in tuple(options.items()):
                candidate=count+size
                if candidate<=need and (candidate not in options or options[candidate][0]>total+size*cost):
                    options[candidate]=(total+size*cost,old+(index,))
        if need in options:
            selected=list(range(low))+list(options[need][1])
            break
    else:
        raise AssertionError("no exact half-volume orbit selection")
    octant=np.zeros((m,m,m),dtype=bool)
    for index in selected:
        for key in set(permutations(groups[index][1])):
            octant[key]=True
    # Distances of the voxel centers to the center of the unit cube.
    coordinate=np.abs(2*np.arange(n)+1-n)//2
    mask=octant[np.ix_(coordinate,coordinate,coordinate)]
    assert mask.sum()*2==mask.size
    assert all(np.array_equal(mask,np.flip(mask,j)) for j in range(3))
    assert all(np.array_equal(mask,mask.transpose(p)) for p in permutations(range(3)))
    return mask


def potential_upper(mask,phi):
    """Energy of a conforming periodic trilinear potential on the voxel corners."""
    weight=np.zeros(mask.shape,dtype=int)
    values=np.zeros(mask.shape)
    for offset in product(range(2),repeat=3):
        weight+=np.roll(mask,offset,(0,1,2))
        values+=np.roll(mask*phi,offset,(0,1,2))
    scale=2**16
    rounded=np.rint(scale*values/np.maximum(1,weight))
    assert np.all(np.isfinite(rounded)) and float(np.max(np.abs(rounded)))<2**50
    nodes=rounded.astype(np.int64)
    energy=0
    for j in range(3):
        jump=np.roll(nodes,-1,j)-nodes+scale*(j==0)
        assert int(np.max(np.abs(jump)))**2*mask.size<2**62
        tangents=tuple(k for k in range(3) if k!=j)
        edges={off:np.roll(jump,off,tangents)[mask] for off in product((0,-1),repeat=2)}
        # Tensor product of the two linear finite-element mass matrices.
        for a,va in edges.items():
            for b,vb in edges.items():
                multiplicity=2**sum(i==k for i,k in zip(a,b))
                energy+=multiplicity*int(np.sum(va*vb,dtype=np.int64))
    return Q(energy,36*mask.size*scale**2)


def trial(mask):
    """Find an approximate flux and round it to an exactly solenoidal RT0 field."""
    sides=[mask & np.roll(mask,-1,j) for j in range(3)]
    rhs=sides[0].astype(float)-np.roll(sides[0],1,0)
    degree=sum(s.astype(float)+np.roll(s,1,j) for j,s in enumerate(sides))
    degree=np.maximum(1,degree)
    potential=np.zeros(mask.shape)
    res=rhs.copy()
    direction=res/degree
    energy=float(np.sum(res*direction))
    for _ in range(8*mask.shape[0]+120):
        if energy<1.e-21:
            break
        image=np.zeros(mask.shape)
        for j,s in enumerate(sides):
            grad=s*(direction-np.roll(direction,-1,j))
            image+=grad-np.roll(grad,1,j)
        alpha=energy/np.sum(direction*image)
        potential+=alpha*direction
        res-=alpha*image
        z=res/degree
        updated=float(np.sum(res*z))
        direction=z+(updated/energy)*direction
        energy=updated
    rounded=np.array([np.rint((2**18)*s*((j==0)+np.roll(potential,-1,j)-potential))
                      for j,s in enumerate(sides)])
    assert np.all(np.isfinite(rounded)) and 72*mask.size*float(np.max(np.abs(rounded)))<2**61
    currents=rounded.astype(np.int64)
    # Balance all rounded face currents on a spanning forest of this phase.
    divergence=sum(face-np.roll(face,1,j) for j,face in enumerate(currents)).ravel()
    total=mask.size
    ids=np.arange(total).reshape(mask.shape)
    forward=[np.roll(ids,-1,j).ravel() for j in range(3)]
    back=[np.roll(ids,1,j).ravel() for j in range(3)]
    phase=mask.ravel()
    seen=np.zeros(total,dtype=bool)
    flow=currents.reshape(3,-1)
    for root in np.flatnonzero(phase):
        if seen[root]:
            continue
        pending=deque([root])
        seen[root]=True
        tree=[]
        while pending:
            node=pending.popleft()
            for j in range(3):
                for adj,sign in ((forward[j][node],1),(back[j][node],-1)):
                    if phase[adj] and not seen[adj]:
                        pending.append(adj)
                        seen[adj]=True
                        tree.append((node,adj,j,sign))
        for parent,child,j,sign in reversed(tree):
            amount=divergence[child]
            index=parent if sign==1 else child
            flow[j,index]+=sign*amount
            divergence[parent]+=amount
            divergence[child]=0
        assert divergence[root]==0

    assert not np.any(sum(f-np.roll(f,1,j) for j,f in enumerate(currents)))
    assert all(not np.any(f[~s]) for f,s in zip(currents,sides))
    # Use Python integers for the energy, which is exact after rounding.
    mean=sum(map(int,flow[0]))
    quadratic=0
    for j,face in enumerate(currents):
        left=map(int,np.roll(face,1,j).ravel())
        right=map(int,face.ravel())
        quadratic+=sum(a*a+a*b+b*b for a,b in zip(left,right))
    lower=Q(3*mean*mean,total*quadratic) if quadratic else Q(0)
    upper=potential_upper(mask,potential)
    assert lower<=upper
    return lower,upper


def main():
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 32
    powers=[float(value) for value in sys.argv[2:]] or [1.25,1.5,1.75]
    for power in powers:
        cell=rounded_cell(n,power)
        (H,Hupper),(L,Lupper)=trial(cell),trial(~cell)
        score=(H+16*L)/25
        down=lambda q: (q.numerator*10**7//q.denominator)/10**7
        print(f"{n}^3 p={power}: H >= {down(H):.7f}, L >= {down(L):.7f}, score >= {down(score):.7f}",flush=True)
        ceiling=lambda q: -((-q.numerator*10**7)//q.denominator)/10**7
        print(f"Upper bounds H <= {ceiling(Hupper):.7f}, L <= {ceiling(Lupper):.7f}, "
              f"score <= {ceiling((Hupper+16*Lupper)/25):.7f}",flush=True)
        if score>=Q(77,300)-Q(116,10**7):
            print("CROSSED unrestricted threshold",score,flush=True)


if __name__=="__main__":
    main()
