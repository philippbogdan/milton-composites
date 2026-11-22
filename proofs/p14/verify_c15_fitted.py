"""Conforming potential and adjoint trials on the C15 Voronoi dual."""
import argparse
import ctypes
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile
from numpy.ctypeslib import ndpointer
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement,permutations,product
from math import comb, factorial, isqrt

import numpy as np
from verify_spatial_c15_edge import geometry
from verify_spatial_bcc_edge import MONOMIALS, MULTS

GROUP=list(product(permutations(range(3)),product((-1,1),repeat=3)))
FCC=np.ones((3,3),dtype=np.int64)-2*np.eye(3,dtype=np.int64)
TRIPLES=list(combinations_with_replacement(range(3),3))
TRIMULT=np.array([6//np.prod([factorial(s.count(i)) for i in range(3)]) for s in TRIPLES],dtype=int)
FOUR=np.array(MULTS)
POT=2**30
FIX=2**36
TEST=2**25


def transform(points,D,perm,sg):
    a=points[...,perm]*sg
    odd=[i for i in range(3) if sg[i]!=sg[(i+1)%3] and sg[i]!=sg[(i+2)%3]]
    if odd: a[...,np.arange(3)!=odd[0]]+=D//4
    return (a@FCC)%D


def codes(x,d):
    return (x[...,0]*d+x[...,1])*d+x[...,2]


def flags():
    scale,all_flags,_=geometry()
    unique={}
    for pts,mass in all_flags:
        can=min(tuple(codes(transform(pts,scale,perm,sg),scale)) for perm,sg in GROUP)
        if can not in unique: unique[can]=pts
    assert len(unique)==17
    return scale,np.array(list(unique.values()))


def reference(n):
    nodes=np.array([(i,j,k) for i in range(n+1) for j in range(i+1) for k in range(j+1)],dtype=np.int64)
    lookup={tuple(x):i for i,x in enumerate(nodes)}
    patches=[]
    for order in permutations(range(3)):
        local=[]
        for x in nodes:
            path=[x]; t=x.copy()
            for i in order:
                t=t.copy(); t[i]+=1
                if tuple(t) not in lookup: break
                path.append(t)
            if len(path)==4: local.append([lookup[tuple(y)] for y in path])
        local=np.asarray(local,dtype=int).reshape(-1,4)
        if len(local): patches.append((order,local))
    assert sum(len(p) for o,p in patches)==n**3
    return nodes,patches


def symmetries(points,D,components,*,distinguished=0,axial=False):
    """Nodal degrees of freedom, including the zero values due to stabilizers."""
    nc=len(components)
    indices=np.full((len(points),nc),np.iinfo(np.int64).max,dtype=np.int64)
    signs=np.zeros_like(indices,dtype=np.int8)
    for perm,sg in GROUP:
        key=codes(transform(points,D,perm,sg),D)
        ip=np.argsort(perm)
        det=np.prod(sg)*(-1)**sum(perm[i]>perm[j] for i,j in ((0,1),(0,2),(1,2)))
        for col,comp in enumerate(components):
            t=tuple(ip[i] for i in comp)
            other=t[:distinguished]+tuple(sorted(t[distinguished:]))
            j=components.index(other)
            sf=np.prod([sg[i] for i in t])*(det if axial else 1)
            code=key*nc+j
            idx=indices[:,col]; sig=signs[:,col]
            # On a tie both signs must agree, or symmetry forces this value to zero.
            sig[(code==idx)&(sf!=sig)]=0
            lower=code<idx
            sig[lower]=sf; idx[lower]=code[lower]
    chosen=signs!=0
    uniq,inv=np.unique(indices[chosen],return_inverse=True)
    ids=np.zeros_like(indices,dtype=np.int32); ids[chosen]=inv+1
    return ids,signs,len(uniq)+1


def stf(t):
    r=np.zeros_like(t)
    for a,I in enumerate(MONOMIALS):
        r[...,a]=t[...,a]
        for i,j in combinations_with_replacement(range(4),2):
            if i==j or I[i]!=I[j]: continue
            others=[I[q] for q in range(4) if q!=i and q!=j]
            for k in range(3): r[...,a]-=t[...,MONOMIALS.index(tuple(sorted(others+[k,k])))]/7
        pairs=int(I[0]==I[1] and I[2]==I[3])+int(I[0]==I[2] and I[1]==I[3])+int(I[0]==I[3] and I[1]==I[2])
        if pairs:
            for i,j in product(range(3),repeat=2):
                r[...,a]+=pairs*t[...,MONOMIALS.index(tuple(sorted((i,i,j,j))))]/35
    return r


def sym4(grad):
    raw=np.empty((len(grad),15))
    for u,I in enumerate(MONOMIALS):
        raw[:,u]=sum(grad[:,TRIPLES.index(I[:j]+I[j+1:]),I[j]] for j in range(4))/4
    return stf(raw)


def fine(proj):
    return stf(np.array([proj[i,j]*proj[k,l] for i,j,k,l in MONOMIALS]))


def power_stretches(pts,scale,weight):
    """Ratios of successive dual flag edges to their zero-weight lengths.

    The primal Delaunay flag stays fixed. Its orthogonal dual flag is
    formed from the power centres of the same nested site simplices.
    """
    from verify_spatial_c15_edge import SITES
    assert scale%8==0 and abs(weight)<Q(1,8)
    origin=pts[0]
    def site_weight(site):
        return weight if all((int(x)+1)%2==0 for x in site) else Q(0)
    site0=tuple((int(x)*8//scale)%8 for x in origin)
    assert site0 in SITES and np.all(origin%(scale//8)==0)
    nearby=[]
    for site in SITES:
        for move in product(range(-2,3),repeat=3):
            v=(np.array(site)+8*np.array(move))*(scale//8)-origin
            d2=int(v@v)
            if 0<d2<=scale**2:
                nearby.append((v,d2,site_weight(site0)-site_weight(site)))
    # Beyond one period the squared-distance gap is greater than 1/4:
    # every power centre below is less than 3/8 of a period from the site.
    assert np.all((origin>=0)&(origin<scale))
    offset=np.full(3,Q(0),dtype=object)
    ratios=[]; incident=set()
    for i,axis in enumerate(np.diff(pts,axis=0),1):
        centre=pts[i]-origin
        face={j for j,(v,d2,_) in enumerate(nearby) if 2*int(v@centre)==d2}
        assert len(face)==i and incident<face
        v,d2,change=nearby[next(iter(face-incident))]
        ratio=(Q(d2,2)+change*scale**2-offset@v)/int(axis@v)
        assert ratio>0, 'weight crosses an orthogonal flag degeneracy'
        offset=offset+ratio*axis
        assert offset@offset<Q(9*scale**2,64)
        for j,(v,d2,change) in enumerate(nearby):
            gap=Q(d2,2)+change*scale**2-offset@v
            assert (gap==0 if j in face else gap>0), 'power diagram has changed incidence'
        ratios.append(ratio)
        incident=face
    return ratios


def build(n,f=Q(1,2),knot=None,weight=Q(0)):
    scale,pts=flags()
    unit,paths=reference(n)
    if knot is None:
        assert f*n==int(f*n)
        knot=int(f*n)
    assert 0<knot<n
    t0=Q(knot,n)
    all_nodes=[]; patches=[]; exact=[]; start=0
    for p in pts:
        delta=np.diff(p,axis=0)
        dual=power_stretches(p,scale,weight) if weight else [Q(1)]*3
        points=n*p[0]+unit@delta
        all_nodes.append(points)
        lengths=(delta*delta).sum(axis=1)
        pr=np.array([[[Q(int(a)*int(b),int(q)) for b in v] for a in v] for v,q in zip(delta,lengths)])
        qdirs=np.array([[Q(int(i)*n*scale,int(q)) for i in v] for v,q in zip(delta,lengths)])
        eye=np.array([[Q(i==j) for i in range(3)] for j in range(3)])
        vol=Q(192*abs(int(delta[0]@np.cross(delta[1],delta[2]))),6*(scale*n)**3)
        for rank in range(4):
            stretch=np.array([(1-f)/(1-t0)]*rank+[f*d/t0 for d in dual[rank:]])
            rank_volume=vol*np.prod(stretch)
            physical_dirs=qdirs/stretch[:,None]
            theta=Q(3-rank,3)
            h=((1-f)*eye-np.sum(pr[:rank],axis=0))/3
            g=np.array([[(int(j==a)*h[b,c]+int(j==b)*h[a,c]+int(j==c)*h[a,b])/3
                         for j in range(3)] for a,b,c in TRIPLES])
            b=fine(pr[0])/3 if rank==1 else fine(pr[2])/4 if rank==2 else np.full(15,Q(0),dtype=object)
            for order,all_ids in paths:
                s=np.sum(unit[all_ids].sum(axis=1)>4*knot,axis=1)
                ids=all_ids[s==rank]
                if len(ids):
                    patches.append((start+ids,physical_dirs[np.array(order)].astype(float),float(rank_volume),float(theta),g.astype(float),b.astype(float)))
                    exact.append((physical_dirs[np.array(order)],rank_volume,theta,g,b))
        start+=len(unit)
    for rank in range(4):
        volume=sum(len(p[0])*geo[1] for p,geo in zip(patches,exact) if geo[2]==Q(3-rank,3))
        assert volume==comb(3,rank)*f**(3-rank)*(1-f)**rank
    return patches,np.concatenate(all_nodes),scale*n,exact


def dofs(points,D,axial):
    comps=[(a,)+s for s in TRIPLES for a in range(3)] if axial else TRIPLES
    return symmetries(points,D,comps,distinguished=int(axial),axial=axial)


@lru_cache(maxsize=1)
def csr_function():
    cache=Path(__file__).parent/'__pycache__'
    cache.mkdir(exist_ok=True)
    lib=cache/'c15_csr.so'
    src=Path(__file__).with_name('c15_csr.cpp')
    if not lib.exists() or lib.stat().st_mtime<src.stat().st_mtime:
        with tempfile.TemporaryDirectory(dir=cache) as build_dir:
            compiled=Path(build_dir)/lib.name
            subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(src),'-o',str(compiled)],check=True)
            compiled.replace(lib)
    fn=ctypes.CDLL(str(lib.resolve())).c15_matvec
    ind=ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    dbl=ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    fn.argtypes=[ctypes.c_int,ind,ind,dbl,dbl,dbl]
    fn.restype=None
    return fn


def sparse(patches,space):
    ids,sg,nodes=space
    # A fitted orthoscheme couples only successive, mutually perpendicular edges.
    # Accumulate these edges on each flag before identifying symmetric components.
    nbase=len(ids)
    keys=[]; vals=[]
    for cells,dirs,vol,*_ in patches:
        for k in range(3):
            keys.append(cells[:,k].astype(np.int64)*nbase+cells[:,k+1])
            vals.append(np.full(len(cells),vol*np.dot(dirs[k],dirs[k])))
    base,inv=np.unique(np.concatenate(keys),return_inverse=True)
    weights=np.bincount(inv,weights=np.concatenate(vals))[:,None]
    left,right=ids[base//nbase],ids[base%nbase]
    sl,sr=sg[base//nbase],sg[base%nbase]
    diag=np.zeros(nodes)
    for ii,ss in ((left,sl),(right,sr)):
        diag+=np.bincount(ii.ravel(),weights=(weights*ss*ss).ravel(),minlength=nodes)
    key=(np.minimum(left,right).astype(np.int64)*nodes+np.maximum(left,right)).ravel()
    value=(-weights*sl*sr).ravel()
    idx=value!=0
    key,inv=np.unique(key[idx],return_inverse=True)
    val=np.bincount(inv,weights=value[idx])
    i,j=(key//nodes).astype(np.int32),(key%nodes).astype(np.int32)
    same=i==j
    diag+=np.bincount(i[same],weights=2*val[same],minlength=nodes)
    i,j,v=i[~same],j[~same],val[~same]; diag[0]=1.
    assert min(diag)>0
    row=np.concatenate((i,j,np.arange(nodes,dtype=np.int32)))
    col=np.concatenate((j,i,np.arange(nodes,dtype=np.int32)))
    data=np.concatenate((v,v,diag))
    order=np.argsort(row,kind='stable')
    ptr=np.concatenate(([0],np.bincount(row,minlength=nodes).cumsum())).astype(np.int32)
    col=col[order]; data=data[order]
    fn=csr_function()
    def apply(x):
        y=np.empty_like(x)
        fn(nodes,ptr,col,data,x,y)
        return y
    return apply,diag


def load(patches,space,sources):
    ids,sg,nodes=space
    rhs=np.zeros(nodes)
    for (cells,dirs,vol,*_),field in zip(patches,sources):
        for j in range(3):
            y=(field@dirs[j])*vol
            for k,s in ((j,-1),(j+1,1)):
                ind=ids[cells[:,k]]
                rhs+=np.bincount(ind.ravel(),weights=(s*y*sg[cells[:,k]]).ravel(),minlength=nodes)
    rhs[0]=0
    return rhs


def solve(system,rhs):
    multiply,diag=system
    x=np.zeros_like(rhs); r=rhs.copy(); d=r/diag
    initial=rr=np.dot(r,d)
    for _ in range(2000):
        v=multiply(d)
        step=rr/np.dot(d,v)
        x+=step*d; r-=step*v
        z=r/diag; rr1=np.dot(r,z)
        if rr1<1e-20*initial: break
        d=z+(rr1/rr)*d; rr=rr1
    return np.rint(POT*x).astype(np.int64)


def gradients(values,space,cells,dirs):
    ids,sg,nodes=space
    nodal=values[ids[cells]]*sg[cells]
    return np.einsum('ntc,tj->ncj',np.diff(nodal,axis=1).astype(float)/POT,dirs)


def curls(f):
    """Right hand sides corresponding to the three components of a vector potential."""
    return np.concatenate([np.cross(np.eye(3)[a],f)[:,:,None,:] for a in range(3)],axis=2).reshape(len(f),30,3)


def scalar(a,b):
    return np.einsum('ntj,ntj,t->',a,b,TRIMULT)


def grid_floor(array):
    return np.array([int((Q(v)*FIX).__floor__()) for v in array.flat],dtype=np.int64).reshape(array.shape)


def integer_gradients(values,space,cells,dirs):
    ids,signs,_=space
    nodes=values[ids[cells]]*signs[cells]
    diff=np.diff(nodes,axis=1)
    lim=int(np.max(abs(diff)))
    result=np.zeros((len(cells),diff.shape[-1],3),dtype=np.int64)
    for k,j in product(range(3),repeat=2):
        factor=dirs[k,j]*Q(FIX,POT)
        assert lim*abs(factor.numerator)<2**59
        result[:,:,j]+=(diff[:,k,:]*factor.numerator)//factor.denominator
    return result


def exact_stf_times_35(v):
    """Integer formula for 35 times the orthogonal trace-free projection."""
    assert int(np.max(abs(v)))<2**48  # Each row sums fewer than 160 input magnitudes.
    v=v.astype(np.int64)
    u=35*v
    for a,I in enumerate(MONOMIALS):
        for i in range(4):
            for j in range(i):
                if I[i]==I[j]:
                    others=[I[q] for q in range(4) if q!=i and q!=j]
                    for k in range(3):
                        u[:,a]-=5*v[:,MONOMIALS.index(tuple(sorted(others+[k,k])))]
        p=sum(int(I[i]==I[j] and I[k]==I[l]) for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2)))
        if p:
            for i,j in product(range(3),repeat=2):
                u[:,a]+=p*v[:,MONOMIALS.index(tuple(sorted((i,i,j,j))))]
    return u


def idot(a,b,weights):
    """Exact integer sum via two base-2^18 digits, with checked accumulator bounds."""
    a,b=np.broadcast_arrays(a,b)
    assert a.ndim==3 and len(weights)==a.shape[1]
    base=2**18
    # Every signed product in each digit sum has magnitude bounded by limit^2.
    limit=max(base,(int(np.max(abs(a)))+base-1)//base,(int(np.max(abs(b)))+base-1)//base)
    assert limit**2*len(a)*a.shape[2]*int(np.sum(weights))<2**62
    ah,al=np.divmod(a,base)
    bh,bl=np.divmod(b,base)
    def inner(x,y):
        return int(np.einsum('ntj,ntj,t->',x,y,weights,dtype=np.int64))
    return base**2*inner(ah,bh)+base*(inner(ah,bl)+inner(al,bh))+inner(al,bl)


def sqrt_upper(x):
    unit=10**15
    scaled=x*unit**2
    return Q(1+isqrt(scaled.numerator//scaled.denominator),unit)


def prism_menu(dirs,b,split_prisms=False,stopped_prisms=False):
    """Rational mean fourth tensors and conditional variances of coated prisms."""
    # A rank-two prism has b=STF(n^4)/4. Select its two perpendicular tangents.
    def tensor4(vectors):
        return np.array([np.prod([v[i] for v,i in zip(vectors,I)]) for I in MONOMIALS])
    ranking=[]
    for v in dirs:
        L=v@v
        ranking.append((sum(FOUR*b*tensor4([v]*4))/L**2,v))
    u,v,n=[x[1] for x in sorted(ranking,key=lambda x:x[0])]
    assert sum(FOUR*b*tensor4([n]*4))/(n@n)**2==Q(2,35)
    Lu,Lv=u@u,v@v
    ratio=Lu/Lv
    real=np.zeros(15,dtype=object); imag=np.zeros(15,dtype=object)
    for selector in product((0,1),repeat=4):
        j=sum(selector)
        term=tensor4([v if t else u for t in selector])*(-1)**(j//2)*ratio**(j//2)/Lu**2
        if j%2: imag+=term
        else: real+=term
    # The physical imaginary tensor is sqrt(ratio)*imag. Rational points
    # on the resulting ellipse give rotations of the square filling.
    spins=[real/8,-real/8]
    for target in (np.tan(np.pi/8),1.,np.tan(3*np.pi/8)):
        t=Q(round(target/np.sqrt(float(ratio))*1000),1000)
        a=t*t*ratio
        for sign in (-1,1):
            spins.append(((1-a)*real+sign*2*t*ratio*imag)/(8*(1+a)))
    assert all(sum(FOUR*spin*spin)==Q(1,8) for spin in spins)
    values=[b]; variances=[Q(2,3)*Q('.973')/8]
    for g,z in ((Q(1,2),Q('.947213')),(Q(7,10),Q('.86272')),(Q(9,10),Q('.56457')),(Q(1),Q(0))):
        for spin in spins:
            values.append(b+(g-Q(1,3))*spin)
            variances.append((1-g)*z/8)
    if split_prisms or stopped_prisms:
        from square_edge_laminate import angular_pair,stopped_edge_pair
        h=Q(1,3)
        pairs=[angular_pair(h,Q(1,12),v) for v in map(Q,('.02','.09','.18','.33','.43','.58','.76','.99'))]
        if stopped_prisms:
            from finite_staircase_sections import log_lower
            from verify_planar_coated_edge import coated_core_moment
            for g in [Q(i,48) for i in range(1,16)]+[Q(3,10)]:
                staircase=(1-g)*(2*log_lower(1/(1-g))-g)/g
                lower=max(staircase,coated_core_moment(g)/(1-g))
                seed=Q(int(lower*10**8),10**8)
                pairs.append(stopped_edge_pair(h,g,seed))
        for z,c in pairs:
            shift=(1-h)*c
            variance=((1-h)*z-shift**2)/8
            assert variance>=0
            for spin in spins:
                values.append(b+shift*spin)
                variances.append(variance)
    return np.array(values),np.array(variances)


def exact_test(f,patches,geometry_data,space,cspace,primary,dual,curl_pot,mean,tests,enclosure=False,choices=None):
    energy=f*(1-f)/3
    defect=Q(0); main=Q(0)
    fine_energy=Q(0)
    for index,(p,geo,vi) in enumerate(zip(patches,geometry_data,tests)):
        cells=p[0]
        dirs,vol,theta,g,b=geo
        u=integer_gradients(primary,space,cells,dirs)
        d=integer_gradients(dual,space,cells,dirs)
        cg=integer_gradients(curl_pot,cspace,cells,dirs).reshape(len(cells),10,3,3)
        rot=np.stack([cg[:,:,(k+2)%3,(k+1)%3]-cg[:,:,(k+1)%3,(k+2)%3] for k in range(3)],axis=-1)
        gi=grid_floor(g)[None,:,:]
        choice=choices[index] if choices is not None else None
        if choice is not None:
            ids,values,variances=choice
            bi=grid_floor(values)[ids,:,None]
            fine_energy+=vol*theta*sum(int(count)*v for count,v in zip(np.bincount(ids),variances))
        else:
            bi=grid_floor(b)[None,:,None]
            if theta==Q(1,3):
                fine_energy+=vol*theta*len(cells)*Q(2,3)*Q('.973')/8
        v=vi.astype(np.int64)[:,:,None]*(FIX//TEST)
        if enclosure:
            four_sym=np.stack([sum(u[:,TRIPLES.index(I[:j]+I[j+1:]),I[j]] for j in range(4))
                               for I in MONOMIALS],axis=1)
            discrepancy=exact_stf_times_35(four_sym)+140*(bi-v)[:,:,0]
            # sym and STF are norm-one projections; the raw gradient's Frobenius
            # error is at most 27/FIX. The rounded B costs another 9/FIX.
            assert 9*int(np.max(abs(discrepancy)))+140*36<140*FIX//10**6
        sf=exact_stf_times_35(vi)
        assert int(np.max(abs(sf)))*(FIX//TEST)*theta.numerator<2**60
        wi=(sf*((FIX//TEST)*theta.numerator))//(35*theta.denominator)
        w=np.stack([[wi[:,MONOMIALS.index(tuple(sorted(c+(j,))))] for j in range(3)] for c in TRIPLES]).transpose(2,0,1)
        assert max(int(np.max(abs(x))) for x in (u,d,v,gi,w,bi))<=2*FIX
        # |u-G| has componentwise error at most four fixed-point units.
        e=abs(u-gi)+4
        energy+=vol*(Q(idot(e,e,TRIMULT),FIX**2)-len(cells)*sum(
            int(m)*sum(x*x for x in row) for m,row in zip(TRIMULT,g)))
        # A gradient costs three units, its antisymmetric difference costs six.
        r=abs(w-mean-d-rot)+10
        defect+=vol*Q(idot(r,r,TRIMULT),FIX**2)
        pair=idot(u,w,TRIMULT)+idot(gi-u,d,TRIMULT)
        local=2*pair+theta*(2*idot(v,bi,FOUR)-idot(v,v,FOUR))
        main+=vol*local/FIX**2
    assert energy>0 and defect>0
    # Lower rounding for two bilinear pairings and the local fourth coefficient.
    # Each normalized tensor contains 81 entries counted with multiplicity.
    main-=Q(5600,FIX)
    product_bound=sqrt_upper(energy*defect)
    lower=(main+fine_energy-2*product_bound)*35/(8*f*(1-f))
    print('exact rational certificate, rounded down',int(lower*10**10)/10**10,flush=True)
    if enclosure:
        residual=(sqrt_upper(4*energy/7)+Q(1,10**6))**2
        upper=(main+fine_energy+Q(11200,FIX)+2*product_bound+residual)*35/(8*f*(1-f))
        print('same texture exact upper, rounded up',-int((-upper*10**10).__floor__())/10**10,flush=True)
        return lower,upper
    return lower


def fitted(n,f=Q(1,2),knot=None,weight=Q(0),enclosure=False,coated=False,split_prisms=False,stopped_prisms=False):
    patches,points,D,exact=build(n,f,knot,weight)
    space=dofs(points,D,False)
    sys=sparse(patches,space)
    print('subdivisions',n,'tetrahedra',sum(len(p[0]) for p in patches),'scalar component degrees of freedom',space[2],flush=True)
    g=[p[4] for p in patches]
    primary=solve(sys,load(patches,space,g))
    U=[]; W=[]; tests=[]; E=float(f*(1-f)/3); wmean=np.zeros((10,3))
    main=0.; local_energy=0.; choices=[]
    menus={}
    for (cells,dirs,vol,t,g,b),geo in zip(patches,exact):
        u=gradients(primary,space,cells,dirs)
        U.append(u)
        estimated=sym4(u)
        choice=None
        if (coated or split_prisms or stopped_prisms) and geo[2]==Q(1,3):
            key=(tuple(geo[0].flat),tuple(geo[4]))
            if key not in menus:
                menus[key]=prism_menu(geo[0],geo[4],split_prisms,stopped_prisms)
            values,variances=menus[key]
            floats=values.astype(float)
            addition=(floats**2)@FOUR+variances.astype(float)
            ids=np.argmax(2*(estimated*FOUR)@floats.T+addition,axis=1)
            b=floats[ids]
            local_energy+=vol*t*np.sum(variances.astype(float)[ids])
            choice=(ids,values,variances)
        elif geo[2]==Q(1,3):
            local_energy+=vol*t*len(cells)*float(Q(2,3)*Q('.973')/8)
        choices.append(choice)
        v=estimated+b
        # The actual variational test is this dyadic symmetric tensor.
        vi=np.rint(v*TEST).astype(np.int32)
        tests.append(vi)
        v=vi/TEST
        rhs=stf(t*v)
        field=np.stack([[rhs[:,MONOMIALS.index(tuple(sorted(c+(j,))))] for j in range(3)] for c in TRIPLES]).transpose(2,0,1)
        W.append(field)
        wmean+=vol*np.sum(field,axis=0)   # replaced below by its cubic invariant part
        E+=vol*(scalar(u,u)-2*scalar(u,np.broadcast_to(g,u.shape)))
        main+=vol*(2*(scalar(u,field)+np.sum(v*t*b*FOUR))-np.sum(t*v*v*FOUR))
    # A cell average is cubically invariant. Normalized by 48, this group average
    # of the volume-weighted fundamental tetrahedra equals the full-cell mean.
    axial=sum(wmean[TRIPLES.index((j,j,j)),j] for j in range(3))/3
    mix=sum(wmean[TRIPLES.index(tuple(sorted((i,j,j)))),i] for i in range(3) for j in range(3) if i!=j)/6
    wmean[:]=0.
    for c,j in product(range(10),range(3)):
        count=sorted(Counter(TRIPLES[c]+(j,)).values())
        if count==[4]: wmean[c,j]=axial
        if count==[2,2]: wmean[c,j]=mix
    mean=np.rint(FIX*wmean).astype(np.int64)
    wmean=mean/FIX
    dual=solve(sys,load(patches,space,W))
    del sys
    cspace=dofs(points,D,True)
    csys=sparse(patches,cspace)
    cpot=solve(csys,load(patches,cspace,[curls(w) for w in W]))
    err=0.; correction=0.
    for (cells,dirs,vol,t,g,b),u,w in zip(patches,U,W):
        grad=gradients(dual,space,cells,dirs)
        curlgrad=gradients(cpot,cspace,cells,dirs).reshape(len(cells),10,3,3)
        rot=np.stack([curlgrad[:,:,(k+2)%3,(k+1)%3]-curlgrad[:,:,(k+1)%3,(k+2)%3] for k in range(3)],axis=-1)
        residual=w-wmean-grad-rot
        err+=vol*scalar(residual,residual)
        correction+=vol*scalar(grad,np.broadcast_to(g,u.shape)-u)
    value=(main+2*correction+local_energy)*float(Q(35,8)/(f*(1-f)))
    allowance=2*np.sqrt(max(E,0)*err)*float(Q(35,8)/(f*(1-f)))
    print('primary error squared',E,'adjoint error squared',err,'nominal',value,'loss',allowance,'lower',value-allowance,flush=True)
    bound=exact_test(f,patches,exact,space,cspace,primary,dual,cpot,mean,tests,enclosure,choices)
    from majority_edge_profiles import C15_DUALS
    reference={Q(1,2):(32,16),Q(7,10):(20,14),Q(4,5):(20,16),Q(9,10):(20,15),
               Q(37,40):(24,21),Q(47,50):(24,21),Q(19,20):(28,25),Q(24,25):(28,25)}
    actual_knot=knot if knot is not None else int(n*f)
    if not weight and reference.get(f)==(n,actual_knot):
        assert (bound[0] if enclosure else bound)>dict(C15_DUALS)[f]
    return bound


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mesh',nargs='*',type=int,default=[32])
    cli.add_argument('--fraction',type=Q,default=Q(1,2))
    cli.add_argument('--weight',type=Q,default=Q(0),help='power weight on the eight diamond sites in a unit cube')
    cli.add_argument('--enclose',action='store_true',help='also certify an upper bound for this fixed texture')
    cli.add_argument('--coat-prisms',action='store_true',help='choose a certified oriented planar coating in each prism element')
    cli.add_argument('--split-prisms',action='store_true',help='also offer finite split laminates as oriented planar prism fillings')
    cli.add_argument('--stopped-prisms',action='store_true',help='also offer stopped staircases with planar edge seeds in the prisms')
    cli.add_argument('--knot',type=int,help='number of grid intervals below the physical fraction in each flag coordinate')
    a=cli.parse_args()
    for n in a.mesh: fitted(n,a.fraction,a.knot,a.weight,a.enclose,a.coat_prisms,a.split_prisms,a.stopped_prisms)
