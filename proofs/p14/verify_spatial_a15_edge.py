"""Continuum Fourier trial on the A15 periodic Voronoi construction."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, lcm

import numpy as np

from verify_dilute_matrix_duals import A15_SITES, a15_geometry
from verify_spatial_bcc_edge import PI, corrected_certificate, phase_roots, representatives, y4


@lru_cache(maxsize=None)
def short_first_order(den):
    diff = np.arange(den//32+1)
    t = -2j*float(PI)*diff/den
    values = np.zeros_like(t)
    for j in range(15,-1,-1):
        values = values*t + 1/factorial(j+1)
    return values


def clustered_integral(relative, order, den):
    """Simplex exponential series for a cluster of real phase nodes of span below pi/16."""
    if order == 1:
        return short_first_order(den)[relative[:,-1]]
    angles = -2*float(PI)*relative/den
    homogeneous = np.zeros((len(angles),16))
    homogeneous[:,0] = 1
    for t in angles[:,1:].T:
        for j in range(1,16):
            homogeneous[:,j] += t*homogeneous[:,j-1]
    coefficients = np.array([1j**j/factorial(j+order) for j in range(16)])
    return homogeneous@coefficients


def stable_simplex(nodes, den, roots):
    """Sorted exponential divided differences with a separate short-span formula."""
    q = np.sort(nodes,axis=1)
    value = roots[q%den]
    for order in range(1,q.shape[1]):
        diff = q[:,order:]-q[:,:-order]
        quot = (value[:,1:]-value[:,:-1])*(1j*den/(2*float(PI)))/np.maximum(diff,1)
        value = np.where(diff==0, roots[q[:,order:]%den]/factorial(order),quot)
        rows,cols = np.nonzero((diff>0)&(32*diff<den))
        if len(rows):
            selected = q[rows[:,None],cols[:,None]+np.arange(order+1)]
            offset = selected[:,:1]
            value[rows,cols] = roots[offset[:,0]%den]*clustered_integral(selected-offset,order,den)
    return value[:,0]


def check_clustered_nodes():
    """Compare short, repeated and widely separated nodes with an 80-digit calculation."""
    import mpmath as mp
    den = 33600
    roots = phase_roots(den).astype(np.complex128)
    samples = np.array([[0,1,2,3],[0,0,0,1],[2,2,800,800],[-100,0,1,2200],
                        [-40000,-39000,-38999,80000],[0,1050,2100,3150]])
    with mp.workdps(80):
        def divided(nodes):
            if nodes[0] == nodes[-1]:
                return mp.exp(nodes[0])/factorial(len(nodes)-1)
            return (divided(nodes[1:])-divided(nodes[:-1]))/(nodes[-1]-nodes[0])
        for order in range(1,4):
            q = samples[:,:order+1]
            exact = [complex(divided(tuple(-2j*mp.pi*int(t)/den for t in row))) for row in q]
            assert np.max(abs(stable_simplex(q,den,roots)-exact)) < 1e-13


def canonical(centre, scale):
    return tuple((centre-(centre[0]//scale)*scale).ravel())


@lru_cache(maxsize=1)
def integer_flags():
    _,flags = a15_geometry()
    scale = lcm(*(x.denominator for flag in flags for pt in flag for x in pt))
    assert scale == 3360
    flags = [np.array([[int(x*scale) for x in row] for row in flag],dtype=np.int64) for flag in flags]
    keys = {canonical(flag,scale) for flag in flags}
    assert len(keys) == len(flags)
    selected = []
    determinant_sum = 0
    for centre in flags:
        reverse = canonical(-centre,scale)
        assert reverse in keys
        if canonical(centre,scale) < reverse:
            delta = np.diff(centre,axis=0)
            determinant = abs(int(delta[0]@np.cross(delta[1],delta[2])))
            determinant_sum += 2*determinant
            selected.append((centre,determinant))
    assert determinant_sum == 6*scale**3 and 2*len(selected)==len(flags)
    # An odd axis permutation requires a half translation. Signs preserve the sites.
    sites = {tuple(v) for v in A15_SITES}
    for perm in permutations(range(3)):
        shift = 2*(sum(perm[i]>perm[j] for i,j in ((0,1),(0,2),(1,2)))%2)
        for signs in product((-1,1),repeat=3):
            assert {tuple((s*v[k]+shift)%4 for s,k in zip(signs,perm)) for v in sites} == sites
    return scale,selected


def coefficients(f, degree):
    rep = representatives(degree)
    scale,flags = integer_flags()
    den = scale*f.denominator
    roots = phase_roots(den).astype(np.complex128)
    rank_data = np.zeros((len(rep),4),dtype=np.longdouble)
    fine = np.zeros((len(rep),15),dtype=np.longdouble)
    for centre,determinant in flags:
        delta = np.diff(centre,axis=0)
        unit = delta/np.sqrt(np.sum(delta*delta,axis=1))[:,None]
        base = rep@centre.T
        left = base*(f.denominator-f.numerator)
        right = base*f.numerator
        for rank in range(4):
            volume = Q(2*determinant,scale**3)*f**(3-rank)*(1-f)**rank
            low = stable_simplex(left[:,:rank+1],den,roots)
            high = stable_simplex(right[:,rank:],den,roots)
            piece = np.real(low*high)*float(volume)
            rank_data[:,rank] += piece
            if rank in (1,2):
                moment = y4(unit[0])/3 if rank==1 else y4(unit[2])/4
                fine += piece[:,None]*moment
    expected = [float(f**3),float(3*f*f*(1-f)),float(3*f*(1-f)**2),float((1-f)**3)]
    assert np.max(abs(rank_data[0]-expected)) < 1e-12
    assert np.max(abs(np.sum(rank_data[1:],axis=1))) < 1e-12
    return rep,rank_data.astype(float),fine.astype(float)


EXAMPLES = {Q(7,10):(31,36,Q('.61092')), Q(4,5):(29,32,Q('.53985')),
            Q(9,10):(31,40,Q('.397433')), Q(19,20):(29,36,Q('.263478'))}


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--fraction',type=Q,default=Q(9,10))
    cli.add_argument('--degree',type=int)
    cli.add_argument('--penalty',type=int)
    args = cli.parse_args()
    default_degree,default_penalty,target = EXAMPLES.get(args.fraction,(23,24,None))
    degree = default_degree if args.degree is None else args.degree
    penalty = default_penalty if args.penalty is None else args.penalty
    if not 0 < args.fraction < 1 or not 1 <= degree <= 31 or penalty < 1:
        cli.error('require an interior core fraction, degree from 1 through 31, and positive penalty')
    check_clustered_nodes()
    val,err = corrected_certificate(args.fraction,degree,penalty,
                                    coefficient_source=coefficients,glide=True)
    from verify_aligned_honeycomb_edge import aligned_edge
    assert aligned_edge(Q(1,3),Q(1,15),48) > Q('.973')
    lower = val+float((1-args.fraction)*35*Q('.973')/96)
    if target is not None and degree==default_degree and penalty==default_penalty:
        assert lower > float(target)
    print("A15 at",args.fraction,"degree",degree,"prism seed .973, lower statistic",
          lower,"allowance",err,flush=True)
