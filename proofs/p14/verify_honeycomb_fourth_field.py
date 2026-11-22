"""Certified fourth angular field on a triangular two-scale honeycomb.

The linear solver only proposes nodal values. The certificate rounds them to
integers, evaluates both squared errors as fractions, and uses Parseval.
"""

import argparse
from fractions import Fraction as Q
from math import isqrt

import numpy as np


def coarse_triangles(f):
    """Primitive triangular lattice coordinates, in units of 1/(6 denominator)."""
    a, b = f.numerator, f.denominator
    unit = 6 * b
    dirs = np.array([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)],dtype=object)
    hexagon = [2 * a * (dirs[i] + dirs[(i + 1) % 6]) for i in range(6)]
    polygons = [(np.zeros(2, dtype=object), hexagon, -1)]
    for i in range(3):
        t = unit * dirs[i]
        l, r = hexagon[i-1], hexagon[i]
        wall = [l, r, t-l, t-r]
        polygons.append((t // 2, wall, i))
    for i in range(2):
        vertices = [np.zeros(2, dtype=object), dirs[i], dirs[i+1]]
        center = 2 * b * (dirs[i] + dirs[i+1])
        triangle = [6 * (b-a) * v + 2 * a * (dirs[i] + dirs[i+1]) for v in vertices]
        polygons.append((center, triangle, -2))
    triangles = [(c, p[i-1], p[i], region) for c,p,region in polygons for i in range(len(p))]
    return unit, triangles


def make_mesh(f, n):
    if not 0 < f < 1 or n < 1:
        raise ValueError("The fraction must be interior and the subdivision count positive.")
    unit, triangles = coarse_triangles(f)
    period = unit * n
    index_type = np.int64 if 32*period**2<2**62 else object
    patches = []
    for c, v1, v2, region in triangles:
        c,v1,v2 = (np.asarray(v,dtype=index_type) for v in (c,v1,v2))
        d, e = v1 - c, v2 - c
        dx, dy = 2*d[0]+d[1], d[1]
        ex, ey = 2*e[0]+e[1], e[1]
        det = int(dx*ey-ex*dy)
        for sign in (1, -1):
            size = n if sign == 1 else n-1
            if size == 0:
                continue
            i, j = np.tril_indices(size)
            origin = n*c + (i-j)[:,None]*d + j[:,None]*e
            if sign == -1:
                origin += d+e
            points = np.stack([origin, origin+sign*d, origin+sign*e], axis=1) % period
            keys = points[:,:,0] * period + points[:,:,1]
            factor = 2*period*sign*(1 if det > 0 else -1)
            gx = factor*np.array([dy-ey,ey,-dy],dtype=index_type)
            gy = factor*np.array([ex-dx,-ex,dx],dtype=index_type)
            patches.append((keys, gx, gy, abs(det), region))
    flat = np.concatenate([p[0].ravel() for p in patches])
    _, indices = np.unique(flat, return_inverse=True)
    start = 0
    result = []
    for keys, gx, gy, den, region in patches:
        ids = indices[start:start+keys.size].reshape(keys.shape)
        start += keys.size
        result.append((ids,gx,gy,den,region))
    area = sum(len(ids)*den for ids,_,_,den,_ in result)
    assert area == 4*period**2
    for which, expected in [(-1,f*f),(-2,(1-f)**2)]:
        assert sum(len(ids)*den for ids,_,_,den,r in result if r==which) == area*expected
    if n>1:
        # Every refined side must have matching traces in the periodic cell.
        edges = np.concatenate([np.sort(ids[:,[i,(i+1)%3]],axis=1)
                                for ids,*_ in result for i in range(3)])
        _,multiplicities = np.unique(edges[:,0]*(int(indices.max())+1)+edges[:,1],
                                     return_counts=True)
        assert (multiplicities==2).all()
    return result, area, int(indices.max())+1


# Entries are real part and the coefficient of i sqrt(3). In a wall the
# fourth symbol is the conjugate of the second symbol (both are cube roots).
Q2 = ((Q(1),Q(0)),(-Q(1,2),-Q(1,2)),(-Q(1,2),Q(1,2)))


def floating_gradient(numerator,denominator):
    return np.array([int(v)/denominator for v in numerator])


def exact_gradients(a,b,ids,nx,ny,den,scale):
    mag = int(max(abs(a).max(),abs(b).max()))
    width = max(sum(abs(int(v)) for v in nx),sum(abs(int(v)) for v in ny))
    if 48*(width*mag+den*scale)>=2**62:
        nx,ny = nx.astype(object),ny.astype(object)
    return a[ids]@nx,a[ids]@ny,b[ids]@nx,b[ids]@ny


def stiffness_matrix(mesh, nodes):
    keys, data = [], []
    area = sum(len(ids)*den for ids,_,_,den,_ in mesh)
    for ids, nx, ny, den, region in mesh:
        gx, gy = floating_gradient(nx,den),floating_gradient(ny,den)
        stiff = (den/area)*(np.outer(gx,gx)+np.outer(gy,gy)/3)
        keys.append((ids[:,:,None]*nodes+ids[:,None,:]).ravel())
        data.append(np.tile(stiff.ravel(),len(ids)))
    return sparse_system(keys,data,nodes)


def sparse_system(keys, data, nodes):
    keys, inverse = np.unique(np.concatenate(keys),return_inverse=True)
    values = np.bincount(inverse,weights=np.concatenate(data))
    row, col = keys//nodes, keys%nodes
    diagonal = np.bincount(row[row==col],weights=values[row==col],minlength=nodes)
    def multiply(x):
        return np.bincount(row,weights=values*x[col],minlength=nodes)
    return multiply, diagonal


def propose(mesh, nodes, refinement, system, targets):
    rhs = np.zeros((2,nodes))
    area = sum(len(ids)*den for ids,_,_,den,_ in mesh)
    for (ids,nx,ny,den,_),(u,v) in zip(mesh,targets):
        nx,ny = floating_gradient(nx,area),floating_gradient(ny,area)
        for comp, local in enumerate((u*nx+v*ny,v*nx-u*ny/3)):
            loads = np.broadcast_to(2*local,ids.shape)
            np.add.at(rhs[comp],ids.ravel(),loads.ravel())
    return solve_periodic(system,rhs,refinement)


def solve_periodic(system, rhs, refinement):
    multiply, diagonal = system
    fields = []
    for loads in rhs:
        residual = loads-loads.mean()
        direction = residual/diagonal
        norm = np.sum(residual*direction)
        initial = norm
        value = np.zeros_like(loads)
        if initial==0:
            fields.append(value)
            continue
        for _ in range(15*refinement+100):
            product = multiply(direction)
            step = norm/np.sum(direction*product)
            value += step*direction
            residual -= step*product
            scaled = residual/diagonal
            newnorm = np.sum(residual*scaled)
            if newnorm <= 1e-19*initial:
                break
            direction = scaled+(newnorm/norm)*direction
            norm = newnorm
        fields.append(value-value.mean())
    return fields


def squared_integer_norm(real, imag):
    # Object arrays avoid overflow in both squaring and summing.
    real, imag = real.astype(object), imag.astype(object)
    return int(real @ real + 3*(imag @ imag))


def certificate(f, n, wall_ratio=Q(1), triangle_offsets=None):
    mesh, area, nodes = make_mesh(f,n)
    system = stiffness_matrix(mesh,nodes)
    coarse_u = [tuple(-float(q)/2 for q in Q2[region]) if region>=0 else (0,0)
                for *_,region in mesh]
    fields = propose(mesh,nodes,n,system,coarse_u)
    scale = 10**7
    a,b = (np.rint(scale*v).astype(np.int64) for v in fields)
    error = Q(0)
    trial = Q(0)
    moments, targets = [], []
    for ids, nx, ny, den, region in mesh:
        ax,ay,bx,by = exact_gradients(a,b,ids,nx,ny,den,scale)
        div = 12*den*scale
        u,v = Q2[region] if region>=0 else (Q(0),Q(0))
        weight = Q(den,area*div**2)
        # Uc=-q/2 on walls and zero elsewhere.
        err_r = 6*(ax-by)+int(div*u/2)
        err_i = 6*bx+2*ay+int(div*v/2)
        error += weight*squared_integer_norm(err_r,err_i)
        # In the rescaled coarse field the offset on matrix plies is
        # wall_ratio*conjugate(q)/2. Keep the new denominator exact.
        num, denom = wall_ratio.as_integer_ratio()
        real, imag = 6*(ax+by), 6*bx-2*ay
        if wall_ratio != 1 or triangle_offsets is not None:
            real, imag = real.astype(object), imag.astype(object)
        if region == -2 and triangle_offsets is not None:
            dr,di,denom = triangle_offsets(real,imag,div,Q(den,area))
            mat_r,mat_i = denom*real-div*dr,denom*imag-div*di
        else:
            mat_r = denom*real-num*int(div*u/2)
            mat_i = denom*imag+num*int(div*v/2)
        twice_w = 1 if region>=0 else (2 if region==-2 else 0)
        trial += weight*twice_w*squared_integer_norm(mat_r,mat_i)/(2*denom**2)
        rr,ri = twice_w*mat_r, twice_w*mat_i
        targets.append((np.asarray(rr[:,None]/(2*div*denom),dtype=float),
                        -np.asarray(ri[:,None]/(2*div*denom),dtype=float)))
        moments.append((rr,ri,err_r,err_i,weight,denom))

    # Fit J_bar to conjugate(R), where R=(1-theta)(G_z-theta q^2).
    adjoint = propose(mesh,nodes,n,system,targets)
    a,b = (np.rint(scale*v).astype(np.int64) for v in adjoint)
    dual_error, pairing = Q(0), Q(0)
    for (ids,nx,ny,den,_),(rr,ri,err_r,err_i,weight,denom) in zip(mesh,moments):
        ax,ay,bx,by = exact_gradients(a,b,ids,nx,ny,den,scale)
        jr, ji = 12*(ax-by), 12*bx+4*ay
        if wall_ratio != 1 or triangle_offsets is not None:
            jr, ji = jr.astype(object), ji.astype(object)
        dual_error += weight*squared_integer_norm(rr-denom*jr,ri+denom*ji)/(4*denom**2)
        pairing += weight*int(err_r.astype(object)@(6*(ax+by))
                              -3*(err_i.astype(object)@(6*bx-2*ay)))
    return trial, error, dual_error, pairing


def upper_sqrt(value, places=10**9):
    return Q(isqrt(value.numerator*places**2//value.denominator)+1,places)


def certified_z(f,n,tile_fraction=Q(0)):
    t = Q(tile_fraction)
    if not 0 <= t < f < 1:
        raise ValueError("Require tile fraction below overall core fraction, both in [0,1)")
    coarse = (f-t)/(1-t)
    trial,error,dual_error,pairing = certificate(coarse,n,(1+t)/(1-t))
    direct = (upper_sqrt(trial)+upper_sqrt(error))**2
    dual = trial-2*pairing+2*upper_sqrt(error*dual_error)+error
    deficit = (1-t)**3*min(direct,dual)
    if t:
        from finite_staircase_sections import log_lower
        tile_z = (1-t)*(2*log_lower(1/(1-t))-t)/t
        deficit += (1-coarse)**2*t*(1-t)*(1-tile_z)
    z = 1-deficit/(f*(1-f))
    return z,trial,error


def check_claims():
    from finite_staircase_sections import HONEYCOMB, attainable_interval, attained_statistic
    for j,numerator in HONEYCOMB.items():
        f = Q(j,48)
        z,_,_ = certified_z(f,48 if j==24 else 16)
        assert z > Q(numerator,10000)
    f = Q(1,2)
    assert (Q(9371,10000)+f)**2>2
    assert attained_statistic(3,f)>Q(6656,10000)
    planar = ((1,1),(Q(21,20),Q(9,8)))
    spatial = ((1000,1),(1050,Q(21,20)))
    for d,phases,bulks,shears in [
        (2,planar,("83/81","705/688"),("1.059725063","1.059725316")),
        (3,spatial,("3154100/3079","5257175/5132"),("1.024755893","1.024755917")),
    ]:
        for bulk in bulks:
            low,high = attainable_interval(d,*phases,f,bulk)
            assert low < Q(shears[0]) < Q(shears[1]) < high
    # Unrestricted twofold benchmark and the two laminate exclusions.
    phases = ((1,1),(2,2))
    assert attainable_interval(2,*phases,f,"7/5")[1] >= Q(262516,191887)
    assert attainable_interval(2,*phases,f,"10/7")[0] <= Q(114403,83145)
    from finite_staircase_sections import elastic, gaussian_sums, moment_data
    g, tile = Q(3, 10), Q(2, 25)
    assert certified_z(g, 72, tile)[0] > Q("0.9754")
    assert (Q("0.973321")+1-g)**2 > 4*(1-g)
    limits = []
    for z, which in ((Q("0.973321"), 0), (Q("0.9754"), 1)):
        data = moment_data(Q(1), Q(1), g, z, 2)
        limits.append(elastic(Q(1), Q(21,20), g, *data[:2], gaussian_sums(*data)[which]))
    assert limits[0] < Q(56569, 55754) < limits[1]
    for k,m,n,is_lower in [(Q(1),Q(1),Q(9,8),True),(Q(21,20),Q(9,8),Q(1),False)]:
        data = moment_data(k,m,f,Q("0.914214"),2)
        s0,sr = gaussian_sums(*data)
        limit = elastic(m,n,f,*data[:2],s0 if is_lower else sr)
        assert (limit<Q("1.059724950") if is_lower else limit>Q("1.059725468"))
    print("Planar honeycomb and laminate separation, spatial lift and both finite sections verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fraction",type=Q,default=Q(1,2))
    parser.add_argument("--mesh",type=int,default=32)
    parser.add_argument("--tile-fraction",type=Q,default=Q(0))
    parser.add_argument("--check",action="store_true",help="verify the published rational thresholds")
    args = parser.parse_args()
    if args.check:
        check_claims()
    else:
        z,trial,error = certified_z(args.fraction,args.mesh,args.tile_fraction)
        print(f"f={args.fraction}, mesh={args.mesh}, trial^2={float(trial):.10f}, "
              f"error^2={float(error):.10f}, certified z >= {float(z):.10f}")
