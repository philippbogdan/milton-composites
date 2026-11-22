"""An exact cubic null-Lagrangian excluding the spatial upper comparison endpoints."""

from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

import numpy as np
import sympy as sp

from verify_spatial_branching_faces import (CHANGE, INVERSE, integers, normal_grid, rotations,
                                            tensor_rotation, upper_wave_columns)
from verify_spatial_regular_cells import FORTY, FORTY_DATA
from verify_translation_probe_supports import DATA, PHASES


ARCHIVE = Path(__file__).with_name('spatial_upper_cubic_certificates.json')


def phase_embedding(array, indices):
    """Recover full phase coordinates from the specified independent Cartesian entries."""
    selected = array[indices,:]
    pivots = sp.Matrix(selected.tolist()).to_DM().rref()[1]
    assert len(pivots) == len(indices)
    basis = sp.Matrix(array[:,list(pivots)].tolist())
    recover = basis*sp.Matrix(selected[:,list(pivots)].tolist()).inv()
    den = sp.ilcm(*(x.q for x in recover))
    assert np.array_equal(integers(den*recover)@selected,den*array)
    return recover


def cube_group(embeddings,indices):
    reps = []
    for perm in permutations(range(3)):
        for signs in product([-1,1],repeat=3):
            r = sp.eye(3)[list(perm),:]*sp.diag(*signs)
            if r.det() != 1:
                continue
            r = integers(r)
            action = sp.Matrix(np.kron((INVERSE@tensor_rotation(r.T)@CHANGE).T,
                                       tensor_rotation(r)).tolist())/6
            blocks = [(action*embed)[idx,:] for embed,idx in zip(embeddings,indices)]
            for embed,block in zip(embeddings,blocks):
                assert action*embed == embed*block
            reps.append(sp.diag(sp.ones(1),*blocks))
    assert len(reps) == 24
    den = sp.ilcm(*(v.q for m in reps for v in m))
    return [integers(den*m) for m in reps],int(den)


def gradients(data,dimension):
    result = {}
    for key,rows in data.items():
        g = np.zeros((3,dimension),dtype=object)
        for i,entries in enumerate(rows):
            for j,c in entries:
                g[i,j] = c
        result[int(key)] = g
    return result


def check_modes(waves,ia,ib,grad,quadratics):
    a,b,c = waves[:36],waves[36:72],waves[72]
    fa,fb = [],[]
    for (r,_),(action,den) in zip(normal_grid(),rotations()):
        ra,rb = action@a,action@b
        fa.append(ra)
        fb.append(rb)
        modes = np.vstack((den*c,ra[ia],rb[ib]))
        for g in grad.values():
            assert np.all(r[:,:2].T@(g@modes) == 0)
        for terms in quadratics.values():
            h = sum(weight*np.outer(modes[i],modes[j]) for i,j,weight in terms)
            assert np.all(h+h.T == 0)
    return (phase_embedding(np.hstack(fa),ia),phase_embedding(np.hstack(fb),ib))


def row_determinants(a,b,c):
    return (a[:,0]*(b[:,1]*c[:,2]-b[:,2]*c[:,1])+
            a[:,1]*(b[:,2]*c[:,0]-b[:,0]*c[:,2])+
            a[:,2]*(b[:,0]*c[:,1]-b[:,1]*c[:,0]))


def pure_well(data,group,den,grad,coords,x):
    """Evaluate on the degree-three simplex grid of the whole phase support."""
    triples = np.array(list(combinations_with_replacement(range(1+len(coords)),3))).T
    units = np.zeros((1+len(coords),len(group[0])),dtype=object)
    units[1:,coords] = np.eye(len(coords),dtype=int)
    total = np.zeros(triples.shape[1],dtype=object)
    for transform in group:
        z = units@transform.T
        y = x*transform[:,0]+z[triples[0]]+z[triples[1]]+z[triples[2]]
        values = {}
        for i,g in grad.items():
            v = z@g.T
            values[i] = x*(g@transform[:,0])+v[triples[0]]+v[triples[1]]+v[triples[2]]
        for weight,term in data['terms']:
            kind,indices = term[0],term[1:]
            if kind == 'l':
                total += weight*den**2*y[:,indices[0]]
            elif kind == 'q':
                q = data['quadratics'][str(indices[0])]
                total += weight*den*sum(k*y[:,i]*y[:,j] for i,j,k in q)
            else:
                assert kind == 'd'
                total += weight*row_determinants(*(values[i] for i in indices))
    assert np.all(total == 0)
    return len(total)


def mean_polynomial(data,grad):
    coeff = [0,0,0,0]
    for v,term in data['terms']:
        if term[0] == 'l':
            coeff[1] += v*int(term[1]==0)
        elif term[0] == 'q':
            q = data['quadratics'][str(term[1])]
            coeff[2] += v*sum(k for i,j,k in q if i==0 and j==0)
        else:
            cols = np.stack([grad[i][:,0] for i in term[1:]])
            coeff[3] += v*int(sp.Matrix(cols.tolist()).det())
    unit = data['mean_factor']
    assert unit != 0 and [24*v for v in coeff] == [0,unit,-unit,0]


def check(data,phase,parameters):
    waves = integers(upper_wave_columns(phase,parameters))
    ia,ib = data['phase_a'],data['phase_b']
    grad = gradients(data['gradients'],1+len(ia)+len(ib))
    embeddings = check_modes(waves,ia,ib,grad,data['quadratics'])
    group,den = cube_group(embeddings,(ia,ib))
    size_a = pure_well(data,group,den,grad,list(range(1,1+len(ia))),0)
    size_b = pure_well(data,group,den,grad,list(range(1+len(ia),1+len(ia)+len(ib))),1)
    mean_polynomial(data,grad)
    print(f'n={phase[1][1]}: verified curl-free rows, quadratic identities, {size_a}+{size_b} '
          'pure-well interpolation values and normalized mean f(1-f).',flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    certificates = json.loads(ARCHIVE.read_text())
    check(certificates['40'],FORTY,FORTY_DATA[1][:4])
    check(certificates['50'],PHASES,(DATA[1][0],*DATA[1][2:5]))
