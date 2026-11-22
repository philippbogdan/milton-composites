"""Periodic quadratic finite elements and primal/dual bounds for the four rectangles."""
import argparse
from pathlib import Path

import numpy as np
from scipy import linalg, sparse
from scipy.sparse.linalg import splu
from scipy.stats import qmc


def phase_pairs(n, seed, extremes=True):
    """A reproducible mix of general probes and spectral boundary faces."""
    s = qmc.Sobol(8, scramble=True, seed=seed).random_base2((n - 1).bit_length())[:n]
    eigs = np.exp(np.log(.1) * s[:, :4])
    if extremes:
        mask = s[:, 6] < .8
        modes = (s[:, 7] * 80).astype(int)
        for j in range(4):
            flag = (modes // 3**j) % 3
            eigs[mask & (flag == 1), j] = .1
            eigs[mask & (flag == 2), j] = 1.
    eigs /= eigs.max(axis=1)[:, None]
    angles = np.pi * s[:, 4:6]
    c, v = np.cos(angles), np.sin(angles)
    h, k = eigs[:, ::2], eigs[:, 1::2]
    return np.stack((h*c*c+k*v*v, (h-k)*c*v, h*v*v+k*c*c), axis=-1)


def mesh(levels, radial, angular, *, integer_edges=False):
    """Conforming corner mesh. All node keys have exact integer coordinates."""
    scale = 20 * (2**levels) * radial * angular
    id_map, coords, triangles, ids, phases = {}, [], [], [], []
    def idx(key):
        px, py = map(int, key)
        tag = (px % scale, py % scale)
        result = id_map.get(tag)
        if result is None:
            result = len(coords)
            id_map[tag] = result
            coords.append(tag)
        return result
    def triangle(a, b, c, phase):
        corners = np.array((a,b,c), dtype=np.int64)
        edges = (corners + corners[[1,2,0]]) // 2
        ids.append([idx(key) for key in np.concatenate((corners, edges))])
        edges_from_corner = corners[1:] - corners[0]
        triangles.append(edges_from_corner if integer_edges else edges_from_corner / scale)
        phases.append(phase)
    ring_edge = np.array([(angular,j) for j in range(angular+1)] +
                         [(j,angular) for j in reversed(range(angular))])
    for ix, (xa,xb) in enumerate(((0,2),(2,5))):
        for iy, (ya,yb) in enumerate(((0,1),(1,5))):
            phase = 0 if ix != iy else 1
            for x0 in (xa,xb):
                for y0 in (ya,yb):
                    origin = np.array((x0,y0)) * (scale//5)
                    step = np.array((xa+xb-2*x0, ya+yb-2*y0))
                    old = None
                    for shell in range(levels+1):
                        for sub in range(radial if shell < levels else 1):
                            radius = (2*radial-sub) * 2**(levels-shell)
                            cur = origin + ring_edge * step * radius
                            if old is not None:
                                for j in range(2*angular):
                                    triangle(cur[j], old[j], old[j+1], phase)
                                    triangle(cur[j], old[j+1], cur[j+1], phase)
                            old = cur
                    for j in range(2*angular):
                        triangle(origin, old[j], old[j+1], phase)
    return np.asarray(triangles), np.asarray(ids), np.asarray(phases), len(coords)


def stiffness(levels, radial, angular):
    jac, vertices, phase, n = mesh(levels,radial,angular)
    # Rows of jac are the physical edge vectors. Basis gradients act on its inverse transpose.
    ijt = np.linalg.inv(jac).transpose(0,2,1)
    areas = np.abs(np.linalg.det(jac)) / 2
    assert abs(areas.sum()-1) < 1.e-12 and abs(areas[phase==0].sum()-.44) < 1.e-12
    dl = np.array([[-1.,-1.],[1.,0.],[0.,1.]])
    elt = np.zeros((3,len(phase),8,8))
    for bary in ((2/3,1/6,1/6),(1/6,2/3,1/6),(1/6,1/6,2/3)):
        lam = np.array(bary)[:,None]
        edge_deriv = 4 * (lam * dl[[1,2,0]] + lam[[1,2,0]] * dl)
        local_grad = np.concatenate(((4*lam-1)*dl, edge_deriv))
        grad = np.concatenate((local_grad @ ijt, np.broadcast_to(np.eye(2),(len(phase),2,2))), axis=1)
        gx, gy = grad[:,:,0], grad[:,:,1]
        for a,b,k in ((gx,gx,0),(gx,gy,1),(gy,gx,1),(gy,gy,2)):
            elt[k] += a[:,:,None] * b[:,None,:] * (areas/3)[:,None,None]
    vertices = np.column_stack((vertices,np.tile((n,n+1),(len(phase),1))))
    mats = []
    for kind in range(2):
        v = vertices[phase==kind]
        rows = np.broadcast_to(v[:,:,None],(len(v),8,8)).ravel()
        cols = np.broadcast_to(v[:,None,:],(len(v),8,8)).ravel()
        for k in range(3):
            m = sparse.coo_matrix((elt[k,phase==kind].ravel(),(rows,cols)),shape=(n+2,n+2)).tocsc()
            mats.append(m[1:,1:])  # ground one periodic node
    return mats


def reduce_cell(out, levels, radial, angular, snapshots, rank, certify=False):
    mats = stiffness(levels,radial,angular)
    n = mats[0].shape[0]-2
    print(f'{n} potential degrees of freedom', flush=True)
    pars = phase_pairs(snapshots,2134).reshape(-1,6)
    pars = np.vstack(([[1,0,1,.1,0,.1],[.1,0,.1,1,0,1]],pars))
    inner = [m[:-2,:-2] for m in mats]
    force = np.stack([m[:-2,-2:].toarray() for m in mats])
    snapshots_arr = []
    for p in pars:
        mat = sum(c*k for c,k in zip(p,inner))
        factor = splu(mat)
        snapshots_arr.append(-factor.solve(np.einsum('k,kij->ij',p,force)))
    sol = np.concatenate(snapshots_arr,axis=1)
    gram = sol.T @ (sum(inner[j] for j in (0,2,3,5)) @ sol)
    vals, vecs = linalg.eigh((gram+gram.T)/2)
    r = min(rank, np.count_nonzero(vals > max(vals[-1]*1e-14,1e-17)))
    print('retained',r,'next energy eigenvalue',vals[-r-1],flush=True)
    ubasis = sol @ (vecs[:,-r:] / np.sqrt(vals[-r:]))
    basis = np.zeros((n+2,r+2))
    basis[:-2,:-2] = ubasis
    basis[-2:,-2:] = np.eye(2)
    details = {}
    if certify:
        from fe_cert import certified_coeff, error_constants
        outmat, radii = certified_coeff(basis, levels, radial, angular)
        constants = error_constants(outmat, radii)
        print("per-matrix operator-norm radii", radii, flush=True)
        print("uniform error constants", constants, flush=True)
        details = dict(basis=basis, coeff_radii=radii, **constants)
    else:
        outmat = np.array([basis.T @ (m @ basis) for m in mats])
    np.savez(out, coeff=(outmat+outmat.transpose(0,2,1))/2,
             levels=levels, radial=radial, angular=angular, snapshots=snapshots, **details)


def matrix(v):
    a,b,c = np.moveaxis(v,-1,0)
    return np.stack((a,b,b,c),axis=-1).reshape((*v.shape[:-1],2,2))


def flat(a):
    return np.stack((a[...,0,0],a[...,0,1],a[...,1,1]),axis=-1)


def primal(coeff,pairs):
    parts = []
    for q in np.array_split(pairs, max(1, (len(pairs)+31)//32)):
        a = np.einsum('ij,jkl->ikl',q.reshape(-1,6),coeff,optimize=True)
        b = a[:,:-2,-2:]
        parts.append(a[:,-2:,-2:]-b.transpose(0,2,1)@np.linalg.solve(a[:,:-2,:-2],b))
    return np.concatenate(parts)


def dual(p):
    det = p[...,0]*p[...,2]-p[...,1]**2
    return p / det[...,None]


def bounds(coeff,pairs):
    hi = primal(coeff,pairs)
    lo = matrix(dual(flat(primal(coeff,dual(pairs)))))
    return lo,hi


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('out',type=Path)
    parser.add_argument('--levels',type=int,default=17)
    parser.add_argument('--radial',type=int,default=2)
    parser.add_argument('--angular',type=int,default=4)
    parser.add_argument('--snapshots',type=int,default=105)
    parser.add_argument('--rank',type=int,default=84)
    parser.add_argument('--certify',action='store_true')
    a = parser.parse_args()
    reduce_cell(a.out,a.levels,a.radial,a.angular,a.snapshots,a.rank,a.certify)
