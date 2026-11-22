"""Certify the fourth angular energy at the exact bulk of the body-centred cubic dual."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial

import numpy as np

from verify_graded_planar_cell import transform_axis


MONOMIALS = list(combinations_with_replacement(range(3), 4))
MULTS = [24//(factorial(s.count(0))*factorial(s.count(1))*factorial(s.count(2)))
         for s in MONOMIALS]
SCALE = 2**19
PI = np.longdouble("3.141592653589793238462643383279502884")
EXAMPLES = {7: (29, 32), 8: (23, 24), 9: (23, 24)}


def flags():
    """Integer circumcentres in units of one eighth of the cubic period."""
    for axis in range(3):
        e, a, b = np.roll(np.eye(3, dtype=int), axis, axis=1)
        for i, j in product((-1, 1), repeat=2):
            h = 4*(e+i*a+j*b)
            h2 = h-8*(i*a if i == j else j*b)
            tetra = np.array([0*e, 8*e, h, h2])
            for perm in permutations(range(4)):
                verts = tetra[list(perm)]
                centres = [verts[0]]
                for size in range(1, 4):
                    p = verts[1:size+1]-verts[0]
                    candidate = np.rint(p.T @ np.linalg.solve(p@p.T, (p*p).sum(axis=1)/2)).astype(int)
                    assert np.array_equal(2*p@candidate, (p*p).sum(axis=1))
                    # Both the proposed displacement and the true circumcentre lie in the face span.
                    if size == 1:
                        assert not np.any(np.cross(p[0], candidate))
                    if size == 2:
                        assert np.dot(np.cross(p[0], p[1]), candidate) == 0
                    centres.append(verts[0]+candidate)
                c = np.array(centres)
                delta = np.diff(c, axis=0)
                gram = delta@delta.T
                assert np.array_equal(gram, np.diag(np.diag(gram))) and min(gram.diagonal()) > 0
                yield c


def y4(v):
    """Unit trace-free fourth power, using 15 distinct entries with multiplicities."""
    result = []
    for (i, j, k, l), m in zip(MONOMIALS, MULTS):
        one = ((i==j)*v[...,k]*v[...,l]+(i==k)*v[...,j]*v[...,l]+(i==l)*v[...,j]*v[...,k]
               +(j==k)*v[...,i]*v[...,l]+(j==l)*v[...,i]*v[...,k]+(k==l)*v[...,i]*v[...,j])
        two = int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k)
        result.append(np.sqrt(35*m/8)*(v[...,i]*v[...,j]*v[...,k]*v[...,l]-one/7+two/35))
    return np.stack(result, axis=-1)


def representatives(k):
    return np.array(list(combinations_with_replacement(range(k+1), 3)), dtype=int)


@lru_cache(maxsize=None)
def phase_roots(den):
    # Every phase is reduced to the nearest quadrant before evaluating the Taylor polynomial.
    assert np.finfo(np.longdouble).eps <= 2**-63
    j = np.arange(den)
    quadrant = (8*j+den)//(2*den)
    x = PI*(4*j-quadrant*den)/(2*den)
    z = -np.clongdouble(1j)*x
    result = np.ones_like(z)
    for k in range(32, 0, -1):
        result = 1+z*result/k
    return np.array([1, -1j, -1, 1j], dtype=np.clongdouble)[quadrant%4]*result


def simplex(q, den, roots):
    """Divided difference of exp, including coincident phase nodes."""
    q = np.sort(q, axis=-1)
    val = roots[q%den]
    for j in range(1, q.shape[-1]):
        diff = q[...,j:]-q[...,:-j]
        quot = (val[...,1:]-val[...,:-1])*(1j*den/(2*PI))/np.maximum(1, diff)
        val = np.where(diff==0, roots[q[...,j:]%den]/factorial(j), quot)
    return val[...,0]


def coefficients(f, degree):
    """Fourier coefficients of four rank indicators and the conditional mean fine field."""
    rep = representatives(degree)
    den = 8*f.denominator
    roots = phase_roots(den)
    result = np.zeros((len(rep), 4), dtype=np.clongdouble)
    normal = np.zeros((len(rep), 15), dtype=np.clongdouble)
    nums = []
    for centre in flags():
        delta = np.diff(centre, axis=0)
        num = abs(int(np.dot(delta[0], np.cross(delta[1], delta[2]))))
        nums.append(num)
        q = rep@centre.T
        unit = delta/np.sqrt(np.sum(delta*delta, axis=1))[:,None]
        for rank in range(4):
            volume = Q(num, 512)*f**(3-rank)*(1-f)**rank
            low = simplex(q[:,:rank+1]*(f.denominator-f.numerator), den, roots)
            high = simplex(q[:,rank:]*f.numerator, den, roots)
            piece = low*high*(np.longdouble(volume.numerator)/volume.denominator)
            result[:,rank] += piece
            if rank in (1, 2):
                moment = y4(unit[0])/3 if rank == 1 else y4(unit[2])/4
                normal += piece[:,None]*moment
    assert len(nums) == 288 and sum(nums) == 6*512
    assert max(abs(result.imag).max(), abs(normal.imag).max()) < 1e-10
    return rep, result.real.astype(float), normal.real.astype(float)


def extend(rep, values, n, tensor=False, glide=False):
    shape = (n, n, n)+values.shape[1:]
    array = np.zeros(shape, dtype=values.dtype)
    for perm in permutations(range(3)):
        odd = sum(perm[i]>perm[j] for i,j in ((0,1),(0,2),(1,2)))%2
        phase = 1-2*(rep.sum(axis=1)%2) if glide and odd else np.ones(len(rep),dtype=int)
        if tensor:
            entries = [MONOMIALS.index(tuple(sorted(perm[t] for t in s))) for s in MONOMIALS]
        for sg in product((-1, 1), repeat=3):
            frequencies = rep[:,perm]*sg
            idx = tuple(frequencies.T%n)
            if tensor:
                parity = np.prod(np.array(sg)[np.array(MONOMIALS)], axis=1)
                array[idx] = values[:,entries]*parity*phase[:,None]
            else:
                array[idx] = values*phase
    return array


def local_fields(rep, rank, fine):
    lengths = np.sqrt(np.sum(rep*rep, axis=1))
    sym = y4(rep/np.maximum(lengths, 1)[:,None])
    sym[0] = 0
    return (rank@np.array([1, 2/3, 1/3, 0]))[:,None]*sym+fine


def trial(rep, linear, weight, degree, iterations=55, matrix_projection=None, glide=False):
    """Propose real dyadic Fourier coefficients. The independent test checks their energy."""
    # Padding above four times the degree integrates every projected product exactly.
    n = next(size for size in (32,48,64,80,96,112,120,128) if size>4*degree)
    full_weight = extend(rep, weight, n, glide=glide)
    q = np.fft.ifftn(full_weight, norm='forward').real
    short = rep[:,2] <= degree
    little = rep[short]
    rhs_cube = extend(little, linear[short], n, tensor=True, glide=glide)
    if matrix_projection is not None:
        rank3, projection = matrix_projection
        mask = np.fft.ifftn(extend(rep,rank3,n,glide=glide), norm='forward').real
        padded = extend(little,projection,n,tensor=True,glide=glide)
        for j in range(15):
            samples = np.fft.ifftn(padded[...,j], norm='forward').real/SCALE
            rhs_cube[...,j] -= np.fft.fftn(mask*samples,norm='forward').real
    modes = np.rint(n*np.fft.fftfreq(n)).astype(int)
    small = abs(modes) <= degree
    support = small[:,None,None]&small[None,:,None]&small[None,None,:]
    idx = tuple(little.T)
    ints = np.zeros((len(little), 15), dtype=np.int32)
    def inner(a, b):
        return np.einsum('ijk,ijk->', a, b)
    for j in range(15):
        rhs = rhs_cube[...,j]*support
        x = np.zeros_like(rhs)
        r = rhs.copy()
        direction = r.copy()
        initial = rr = inner(r, r)
        if rr == 0:
            continue
        for _ in range(iterations):
            image = np.fft.ifftn(direction, norm='forward').real
            applied = np.fft.fftn(q*image, norm='forward').real*support
            step = rr/inner(direction, applied)
            x += step*direction
            r -= step*applied
            next_rr = inner(r, r)
            if next_rr < 1e-20*initial:
                break
            direction = r+(next_rr/rr)*direction
            rr = next_rr
        ints[:,j] = np.rint(SCALE*x[idx]).astype(np.int32)
    return ints


def transform(a, sign):
    for axis in range(3):
        a = transform_axis(a, axis, sign)
    return a


def autocorrelation(rep, trial_ints, degree, glide=False):
    """Recover the integer coefficients of the squared trial by checked rounding."""
    size = 1 << (4*degree).bit_length()
    assert size <= 128
    whole = extend(rep, trial_ints, size, tensor=True, glide=glide)
    assert np.max(abs(whole)) < SCALE
    assert np.array_equal(whole, np.roll(whole[::-1,::-1,::-1], (1,1,1), axis=(0,1,2)))
    norm2 = int(np.einsum('ijkl,ijkl->', whole, whole, dtype=np.int64))
    assert norm2 < 30000000000
    squared = np.zeros((size,)*3)
    for j in range(15):
        field = transform(whole[...,j].astype(complex), 1)
        squared += field.real**2
    result = transform(squared.astype(complex), -1)/size**3
    val = np.rint(result.real).astype(np.int64)
    assert np.max(abs(result-val)) < .2 and val[0,0,0] == norm2
    return val, whole


def certificate(f, degree, penalty):
    rep, ranks, fine = coefficients(f, 2*degree)
    linear = local_fields(rep, ranks, fine)
    weight = ranks@np.array([1, 1.5, 3, penalty])
    little = rep[rep[:,2]<=degree]
    proposed = trial(rep, linear, weight, degree)
    corr, ints = autocorrelation(little, proposed, degree)
    n = corr.shape[0]
    # Contract the true dyadic trial with the continuum Fourier coefficients.
    small_grid = np.ix_(*(np.arange(-degree, degree+1)%n,)*3)
    small = ints[small_grid].astype(float)/SCALE
    # Build only the required low-frequency linear field.
    sq = 2*degree+1
    lin_cube = extend(little, linear[rep[:,2]<=degree], sq, tensor=True)
    lows = np.ix_(*(np.arange(-degree, degree+1)%sq,)*3)
    lin = float(np.sum(small*lin_cube[lows], dtype=np.longdouble))
    q = extend(rep, weight, n)
    quadratic = float(np.sum(corr*q, dtype=np.longdouble))/SCALE**2
    lin_l1 = np.sum(abs(small))
    quad_l1 = np.sum(abs(corr), dtype=np.int64)/SCALE**2
    assert lin_l1 < 100 and quad_l1 < 100
    # Bounds per entry, including construction of the local spherical harmonic.
    allowance = (2*lin_l1*4e-10+quad_l1*(penalty+6)*1e-10+1e-8)/float(f*(1-f))
    assert allowance < .0001
    lower = (2*lin-quadratic)/float(f*(1-f))-1/(3*penalty)
    return lower-allowance, allowance


def corrected_certificate(f, degree, penalty, *, coefficient_source=coefficients, glide=False):
    """Subtract a finite projection of the coarse field before bounding the pure matrix term."""
    rep,ranks,fine = coefficient_source(f,2*degree)
    short = rep[:,2] <= degree
    little = rep[short]
    linear = local_fields(rep,ranks,fine)
    coarse = linear[short]-fine[short]
    project = np.rint(SCALE*coarse).astype(np.int32)
    weight = ranks@np.array([1,1.5,3,penalty])
    proposed = trial(rep,linear,weight,degree,matrix_projection=(ranks[:,3],project),glide=glide)
    auto,whole = autocorrelation(little,proposed,degree,glide)
    size = auto.shape[0]
    del whole
    other,pwhole = autocorrelation(little,project,degree,glide)
    norm_p = other[0,0,0]/SCALE**2
    del pwhole
    diff,dwhole = autocorrelation(little,proposed-project,degree,glide)
    del dwhole
    cross = auto+other-diff
    mask = extend(rep,ranks[:,3],size,glide=glide)
    q = extend(rep,weight,size,glide=glide)
    def dot(a,b):
        return float(np.sum(a*b,dtype=np.longdouble))
    sq = 2*degree+1
    u = extend(little,proposed,sq,tensor=True,glide=glide).astype(float)/SCALE
    p = extend(little,project,sq,tensor=True,glide=glide).astype(float)/SCALE
    linear_term = dot(u,extend(little,linear[short],sq,tensor=True,glide=glide))
    tail = float(f*(1-f)/3)+norm_p-2*dot(p,extend(little,coarse,sq,tensor=True,glide=glide))
    quadratic = (dot(auto,q)+dot(cross,mask))/SCALE**2
    l1u = np.sum(abs(u))
    l1p = np.sum(abs(p))
    l1c = np.sum(abs(cross),dtype=np.int64)/SCALE**2
    l1a = np.sum(abs(auto),dtype=np.int64)/SCALE**2
    assert max(l1a,l1c,l1p,l1u) < 180
    allowance = (2*4e-10*(l1u+l1p/penalty)+1e-10*((penalty+6)*l1a+l1c)+2e-8)/float(f*(1-f))
    result = (2*linear_term-quadratic-tail/penalty)/float(f*(1-f))-allowance
    return result,allowance


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fraction', type=Q, default=Q(9,10))
    cli.add_argument('--degree', type=int)
    cli.add_argument('--penalty', type=int)
    cli.add_argument('--basic', action='store_true', help='use the uncorrected pure-matrix bound')
    args = cli.parse_args()
    f = args.fraction
    if f not in (Q(7,10), Q(4,5), Q(9,10)):
        cli.error('the verified majority examples use fraction 7/10, 4/5 or 9/10')
    degree, penalty = EXAMPLES[int(f*10)]
    method = certificate if args.basic else corrected_certificate
    value, allowance = method(f, args.degree or degree, args.penalty or (256 if args.basic else penalty))
    from verify_aligned_honeycomb_edge import aligned_edge
    assert aligned_edge(Q(1,3), Q(1,15), 48) > Q(973,1000)
    for planar in (Q(8,9), Q(973,1000)):
        if not args.degree and not args.penalty and not args.basic:
            minimum = {Q(7,10): (.59764, .60684), Q(4,5): (.52622, .53236), Q(9,10): (.38748, .39055)}[f][planar != Q(8,9)]
            assert value+float((1-f)*35*planar/96) > minimum
        print(f, planar, 'spatial lower', value+float((1-f)*35*planar/96),
              'outward allowance', allowance, flush=True)
