"""Generate or replay C15 integer witnesses with one tensor-symmetry orbit in memory at a time.

The layer geometry, polynomial contractions, rounding allowances and final
rational enclosure are those in verify_c15_fitted. A coefficient vector is
stored in the signed, periodic nodal basis of its orbit. A stored choice
selects a rational menu item. The dyadic test is derived by integer arithmetic.
"""
import argparse
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import tempfile
import gc
from zipfile import ZipFile, ZIP_DEFLATED
import numpy as np
from scipy import sparse
import verify_c15_fitted as fe

F=Q(1,2)
WEIGHT=Q(1,125)
CHUNK=4096
AXIAL=[(j,)+c for c in fe.TRIPLES for j in range(3)]
INDEX=np.array([[fe.MONOMIALS.index(tuple(sorted(c+(j,)))) for j in range(3)] for c in fe.TRIPLES])
ORIGINAL_GRAD=fe.integer_gradients

def raw_integer(values, space, cells, directions):
    if space is not None:
        return ORIGINAL_GRAD(values,space,cells,directions)
    nodal=values[cells]
    diff=np.diff(nodal,axis=1)
    limit=int(np.max(np.abs(diff)))
    result=np.zeros((len(cells),diff.shape[-1],3),dtype=np.int64)
    for k in range(3):
        for j in range(3):
            coeff=directions[k,j]*Q(fe.FIX,fe.POT)
            assert abs(coeff.numerator)*limit<2**60
            result[:,:,j]+=(diff[:,k,:]*coeff.numerator)//coeff.denominator
    return result

def orbits(axial):
    comps=AXIAL if axial else fe.TRIPLES
    todo=set(range(len(comps)))
    while todo:
        seed=comps[min(todo)]; orbit=set()
        for perm in permutations(range(3)):
            changed=tuple(perm[i] for i in seed)
            key=(changed[0],)+tuple(sorted(changed[1:])) if axial else tuple(sorted(changed))
            orbit.add(comps.index(key))
        idx=sorted(orbit)
        todo-=orbit
        yield idx,[comps[i] for i in idx]

def get_chunks(n):
    patches,points,D,geometry=fe.build(n,F,n//2,WEIGHT)
    patches=[(cells.astype(np.int32),*rest) for cells,*rest in patches]
    chunks=[];exact=[]
    for patch,geom in zip(patches,geometry):
        for start in range(0,len(patch[0]),CHUNK):
            chunks.append((patch[0][start:start+CHUNK],*patch[1:]))
            exact.append(geom)
    return patches,chunks,points,D,exact

def geometric_edges(patches,node_count,flag_nodes):
    # Distinct flags have disjoint local node numbers. Combine their edge
    # multiplicities before the signed periodic identification.
    by_flag={}
    for cells,dirs,vol,*_ in patches:
        flag=int(cells[0,0])//flag_nodes
        by_flag.setdefault(flag,[]).append((cells,dirs,vol))
    ii=[];jj=[];vv=[]
    for group in by_flag.values():
        keys=[];weights=[]
        for cells,dirs,vol in group:
            for k in range(3):
                keys.append(cells[:,k].astype(np.int64)*node_count+cells[:,k+1])
                weights.append(np.full(len(cells),vol*(dirs[k]@dirs[k])))
        u,ind=np.unique(np.concatenate(keys),return_inverse=True)
        ii.append((u//node_count).astype(np.int32));jj.append((u%node_count).astype(np.int32))
        vv.append(np.bincount(ind,weights=np.concatenate(weights)))
    return np.concatenate(ii),np.concatenate(jj),np.concatenate(vv)

def system(edges,space):
    ids,sign,n=space
    source,target,wt=edges
    matrix=None
    diag=np.zeros(n)
    for col in range(ids.shape[1]):
        left=ids[source,col];right=ids[target,col]
        s=sign[source,col]; t=sign[target,col]
        diag+=np.bincount(left,weights=wt*s*s,minlength=n)
        diag+=np.bincount(right,weights=wt*t*t,minlength=n)
        vals=-wt*s*t
        ok=vals!=0
        off=sparse.coo_matrix((vals[ok],(left[ok],right[ok])),shape=(n,n)).tocsr()
        matrix=off if matrix is None else matrix+off
    del off,vals,left,right,s,t,ok
    diag[0]=1.
    matrix=matrix+matrix.T+sparse.diags(diag,format="csr")
    matrix.sort_indices()
    diag=matrix.diagonal()
    assert np.all(diag>0)
    return matrix.dot,diag

def chunk_field(w15,which,cols):
    if which=='dual':return w15[:,INDEX[cols]]
    return fe.curls(w15[:,INDEX])[:,cols,:]

def load(chunks,space,cols,which,wrows):
    ids,sign,n=space
    rhs=np.zeros(n)
    for i,(cells,dirs,vol,_,g,_) in enumerate(chunks):
        field=g[cols] if which=='primary' else chunk_field(wrows[i],which,cols)
        for k in range(3):
            y=(field@dirs[k])*vol
            for endpoint,orientation in ((k,-1),(k+1,1)):
                raw=cells[:,endpoint]
                np.add.at(rhs,ids[raw].ravel(),(orientation*sign[raw]*y).ravel())
    rhs[0]=0
    return rhs

def exact_tests(raw,cells,geom,bi):
    u=raw_integer(raw,None,cells,geom[0])
    tensor=np.column_stack([sum(u[:,fe.TRIPLES.index(I[:j]+I[j+1:]),I[j]] for j in range(4)) for I in fe.MONOMIALS])
    assert max(abs(int(tensor.min())),abs(int(tensor.max())))<12*fe.FIX
    divisor=140*(fe.FIX//fe.TEST)
    v=(fe.exact_stf_times_35(tensor)+140*bi+divisor//2)//divisor
    assert np.all(abs(v)<2**31)
    return v.astype(np.int32)

def menu_for(geom,menus):
    key=tuple(geom[0].flat),tuple(geom[4])
    if key not in menus:menus[key]=fe.prism_menu(geom[0],geom[4],True,True)
    return menus[key]

def save_array(archive,name,array):
    with archive.open(name+'.npy','w',force_zip64=True) as out:
        np.save(out,array,allow_pickle=False)

def build_or_read(n,path,generate):
    assert n>=4 and n%2==0
    if generate:
        flags_scale,flag_vertices=fe.flags()
    else:
        with np.load(path,allow_pickle=False) as saved:
            flags_scale=int(saved['flags_scale'][0]);flag_vertices=saved['flag_vertices']
        geom_scale,all_flags,_=fe.geometry()
        assert flags_scale==geom_scale
        flat=lambda p:tuple(map(int,p.ravel()))
        eligible={flat(p) for p,_ in all_flags}
        assert flag_vertices.dtype==np.int64 and flag_vertices.shape==(17,4,3) and all(flat(p) in eligible for p in flag_vertices)
        canonical=lambda p:min(tuple(fe.codes(fe.transform(p,flags_scale,perm,sg),flags_scale)) for perm,sg in fe.GROUP)
        assert {canonical(p) for p in flag_vertices}=={canonical(p) for p,_ in all_flags}
        fe.flags=lambda:(flags_scale,flag_vertices)
    fe.integer_gradients=raw_integer
    patches,chunks,points,D,geometry=get_chunks(n)
    edges=geometric_edges(patches,len(points),(n+1)*(n+2)*(n+3)//6) if generate else None
    # Values are de-quotiented here only after the signed periodic basis is constructed.
    fields={}; tests=[];choices=[];wrows=[];means=np.zeros((10,3));menus={}
    archive=ZipFile(path,'w',compression=ZIP_DEFLATED,compresslevel=3,allowZip64=True) if generate else np.load(path,allow_pickle=False)
    try:
        if generate:
            save_array(archive,'subdivisions',np.array([n],dtype=np.int32))
            save_array(archive,'flags_scale',np.array([flags_scale],dtype=np.int64))
            save_array(archive,'flag_vertices',flag_vertices)
        else:assert int(archive['subdivisions'][0])==n
        for which in ('primary','dual','curl'):
            axial=which=='curl'; field=np.zeros((len(points),30 if axial else 10),dtype=np.int64)
            for k,(cols,components) in enumerate(orbits(axial)):
                code=f'{which}_{k}'
                space=fe.symmetries(points,D,components,distinguished=int(axial),axial=axial)
                ids,sign,size=space
                if generate:
                    rhs=load(chunks,space,cols,which,wrows)
                    if np.any(rhs):
                        op=system(edges,space)
                        coef=fe.solve(op,rhs)
                        del op
                    else:coef=np.zeros(size,dtype=np.int64)
                    save_array(archive,code,coef)
                    del rhs
                else:coef=archive[code]
                assert coef.dtype==np.int64 and coef.shape==(size,) and int(coef.min())>-(2**47) and int(coef.max())<2**47
                field[:,cols]=coef[ids]*sign
                print(which,k,len(cols),size,flush=True)
                del space,ids,sign,coef
                gc.collect()
            fields[which]=field
            if which!='primary':continue
            for i,((cells,dirs,vol,theta,g,b),geom) in enumerate(zip(chunks,geometry)):
                choice=None
                if geom[2]==Q(1,3):
                    values,variances=menu_for(geom,menus)
                    if generate:
                        ug=np.einsum('ntc,tj->ncj',np.diff(field[cells],axis=1).astype(float)/fe.POT,dirs)
                        u4=fe.sym4(ug); v=values.astype(float)
                        index=np.argmax(2*(u4*fe.FOUR)@v.T+(v*v)@fe.FOUR+variances.astype(float),axis=1).astype(np.int16)
                        save_array(archive,f'choice_{i}',index)
                    else:index=archive[f'choice_{i}']
                    assert index.dtype==np.int16 and index.shape==(len(cells),) and index.min()>=0 and index.max()<len(values)
                    choice=(index,values,variances)
                    bi=fe.grid_floor(values)[index]
                else:bi=fe.grid_floor(geom[4])[None,:]
                vi=exact_tests(field,cells,geom,bi)
                choices.append(choice)
                if generate:
                    w15=fe.stf(theta*(vi/fe.TEST))
                    wrows.append(w15.astype(np.float32))
                    means+=vol*w15[:,INDEX].sum(axis=0)
        if generate:
            axial=sum(means[fe.TRIPLES.index((i,i,i)),i] for i in range(3))/3
            mix=sum(means[fe.TRIPLES.index(tuple(sorted((i,j,j)))),i] for i in range(3) for j in range(3) if i!=j)/6
            from collections import Counter
            for i,c in enumerate(fe.TRIPLES):
                for j in range(3):
                    counts=sorted(Counter(c+(j,)).values())
                    means[i,j]=axial if counts==[4] else mix if counts==[2,2] else 0.
            mean=np.rint(fe.FIX*means).astype(np.int64);save_array(archive,'mean',mean)
        else:mean=archive['mean']
        assert mean.dtype==np.int64 and mean.shape==(10,3) and int(mean.min())>-(2**47) and int(mean.max())<2**47
        del edges,wrows,menus
        def exact_test_fields():
            for patch,geom,choice in zip(chunks,geometry,choices):
                bi=fe.grid_floor(geom[4])[None,:] if choice is None else fe.grid_floor(choice[1])[choice[0]]
                yield exact_tests(fields['primary'],patch[0],geom,bi)
        lo,hi=fe.exact_test(F,chunks,geometry,None,None,fields['primary'],fields['dual'],fields['curl'],mean,exact_test_fields(),True,choices)
        if n==80:
            counts=np.sum([np.bincount(choice[0],minlength=225)
                           for choice in choices if choice is not None],axis=0)
            assert len(counts)==225 and int(sum(counts))==3264000
            assert tuple(map(int,(counts[0],sum(counts[1:25]),sum(counts[25:33]),
                                  sum(counts[33:97]),sum(counts[97:]))))==(
                1890462,0,10416,924,1362198)
            assert lo>=Q(7001559314,10**10) and hi<=Q(7007313920,10**10)
            print('Verified the submitted filling counts and both claimed rational endpoints.')
        print('Verified exact outward endpoints, in units of 1e-10:',lo.numerator*10**10//lo.denominator,-((-hi.numerator*10**10)//hi.denominator),flush=True)
    finally:
        archive.close()
        fe.integer_gradients=ORIGINAL_GRAD
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('mode',choices=['generate','verify']);arg.add_argument('archive',type=Path);arg.add_argument('--n',type=int)
    a=arg.parse_args()
    if a.mode=='generate' and a.n is None:arg.error('--n is required for generation')
    if a.n is None:
        with np.load(a.archive,allow_pickle=False) as obj:n=int(obj['subdivisions'][0])
    else:n=a.n
    build_or_read(n,a.archive,a.mode=='generate')
