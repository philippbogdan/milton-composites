"""Directed six-load trial Gram matrix and coarse shear bound for the cubic benchmark."""

import argparse
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from verify_cubic_periodic import COMPONENT, IDX, SCALE, grid_dft, independent, roots
from verify_periodic_benchmark import MULT, PAIRS, sinc_samples, strain_fields

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from energy_bounds import inverse, rational_lift


def prime_moduli(period):
    # p < 2^31 keeps a product of two residues within signed 64 bits.
    for j in range(max(1, 10**9//period), (2**31-1)//period):
        p = j*period+1
        if any(p % i == 0 for i in range(3, math.isqrt(p)+1, 2)):
            continue
        for a in range(2, p):
            w = pow(a, (p-1)//period, p)
            if pow(w, period//2, p) != 1:
                yield p, w
                break


def ntt_axis(values, axis, w, p):
    a = np.moveaxis(values, axis, -1)
    size = a.shape[-1]
    bits = size.bit_length()-1
    rev = [int(format(i, f'0{bits}b')[::-1], 2) for i in range(size)]
    b = np.ascontiguousarray(a[..., rev])
    for k in range(1, bits+1):
        width = 1 << k
        block = b.reshape(*b.shape[:-1], size//width, width)
        left, right = block[..., :width//2], block[..., width//2:]
        old = left.copy()
        weights = np.array([pow(w, i*(size//width), p) for i in range(width//2)], dtype=np.int64)
        prod = (right*weights) % p
        left[...] = (old+prod) % p
        right[...] = (old-prod) % p
    return np.moveaxis(b, -1, axis)


def transform(re, im, p, w):
    period = re.shape[-1]
    real = (re % p).astype(np.int64)
    imag = (im % p).astype(np.int64)
    values = (real+imag*pow(w, period//4, p)) % p
    return ntt_axis(ntt_axis(values, -1, w, p), -2, w, p)


def material_coefficients(texture, radius, period):
    size, basis = texture['size'], texture['reciprocal_basis']
    assert type(size) is int and 0 < 2*radius <= size and 'site_map' not in texture
    assert len(basis) == 2 and all(len(n) == 3 and all(type(v) is int for v in n) for n in basis)
    assert independent(basis) and len(texture['quaternions']) == size**2
    angles = roots(2*size)
    dft = grid_dft(texture['quaternions'], size, 2, angles[::2])
    window, de = sinc_samples(size, 2*radius, angles)
    err = F(math.ceil(82+4*de*SCALE), SCALE)
    re = np.zeros((15, period, period), dtype=np.int64)
    im = np.zeros_like(re)
    for u in range(2*radius+1):
        for v in range(0 if u == 0 else -2*radius, 2*radius+1):
            a, b = dft[(u % size)*size+v % size]
            weight = window[u]*window[abs(v)]
            a = [v_*weight//SCALE**2 for v_ in a]
            b = [v_*weight//SCALE**2 for v_ in b] if (u or v) else [0]*15
            re[:, u, v] = re[:, -u, -v] = a
            im[:, u, v], im[:, -u, -v] = b, [-x for x in b]
    return re, im, err


def trial_coefficients(fields, period):
    re = np.zeros((6, 6, period, period), dtype=object)
    im = np.zeros_like(re)
    sizes = []
    identity = np.zeros((6, 6), dtype=object)
    for j, entries in enumerate(fields):
        sizes.append(sum(w*(abs(x)+abs(y)) for _, _, a, b in entries for w, x, y in zip(MULT, a, b)))
        for u, v, a, b in entries:
            re[j, :, u, v], im[j, :, u, v] = a, b
        for i in range(j+1):
            value = 0
            for (u, v, a, b), (s, t, c, d) in zip(entries, fields[i], strict=True):
                assert (u, v) == (s, t)
                value += sum(w*(x*z+y*h) for w, x, y, z, h in zip(MULT, a, b, c, d))
            identity[i, j] = identity[j, i] = value
    weights = np.array(MULT, dtype=object)[None, :, None, None]
    return re*weights, im*weights, identity, sizes


def material_gram(er, ei, mr, mi, bound):
    period = er.shape[-1]
    components = [[COMPONENT[tuple(sorted(i+j))] for j in PAIRS] for i in PAIRS]
    result = np.zeros((6, 6), dtype=object)
    modulus = 1
    for p, w in prime_moduli(period):
        mat = transform(mr, mi, p, w)
        e = transform(er, ei, p, w)
        flux = np.zeros_like(e)
        for i, row in enumerate(components):
            for j, a in enumerate(row):
                flux[:, i] = (flux[:, i]+(mat[a]*e[:, j]) % p) % p
        scale = pow(period**2, -1, p)
        crt_inverse = pow(modulus, -1, p)
        for i in range(6):
            for j in range(i, 6):
                # Each sum fits a signed 64-bit integer after reduction mod p.
                residues = ((e[i]*flux[j]) % p).ravel()
                total = sum(int(part.sum()) for part in np.array_split(residues, 1+len(residues)//10**6))
                value = (total*scale) % p
                new = result[i, j]+modulus*((value-result[i, j])*crt_inverse % p)
                result[i, j] = result[j, i] = new
        modulus *= p
        if modulus > 2*bound:
            result = np.where(result > modulus//2, result-modulus, result)
            assert all(abs(v) <= bound for v in result.flat)
            return result
    raise ArithmeticError('ran out of transform primes')


def majorant(texture, trial):
    fields, den = strain_fields(trial, texture['reciprocal_basis'])
    radius = trial['frequency_radius']
    period = 1 << (4*radius).bit_length()
    mr, mi, err = material_coefficients(texture, radius, period)
    er, ei, identity, sizes = trial_coefficients(fields, period)
    bound = int(np.max(np.abs(mr)+np.abs(mi)))*max(sizes)**2
    numerator = material_gram(er, ei, mr, mi, bound)
    center = (identity+numerator*F(1, SCALE))*F(1, 2*den**2)
    error = np.array([err*v*sum(sizes)/(2*den**2) for v in sizes], dtype=object)
    # Use raw physical strain components. Coefficients of the six test loads
    # are MULT times the traceless mean. The hydrostatic response is exact.
    metric = np.diag(MULT)
    z = np.array([1, 1, 1, 0, 0, 0])
    hydro = np.outer(z, z)*F(1, 3)
    dev = np.eye(6, dtype=int)-hydro
    upper = hydro+dev@metric@(center+np.diag(error))@metric@dev
    return upper, center, error


def shear_root(upper, n):
    assert len(n) == 3 and any(n)
    lift = rational_lift(n)
    inv_acoustic = inverse(lift.T@upper@lift)
    z = np.array([1, 1, 1, 0, 0, 0])
    trace_load = np.diag([F(1, w) for w in MULT])-np.outer(z, z)*F(1, 3)

    def drift(shear):
        change = upper-2*shear*np.diag(MULT)
        traction = change@lift
        return np.sum(trace_load*(change-traction@inv_acoustic@traction.T))

    # Each component of the drift is a concave quadratic with one positive root.
    lo, hi = 0, 10**12
    assert drift(F(0)) > 0
    while drift(F(hi, 10**12)) > 0:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if drift(F(mid, 10**12)) > 0:
            lo = mid
        else:
            hi = mid
    return F(hi, 10**12)


def check_example():
    """Compare every mixed entry with explicit integer Fourier triples."""
    period = 8
    er = np.zeros((6, 6, period, period), dtype=np.int64)
    ei = np.zeros_like(er)
    mr = np.zeros((15, period, period), dtype=np.int64)
    mi = np.zeros_like(mr)
    modes = [(0, 0), (1, 0), (0, 1), (1, -1)]
    rng = np.random.default_rng(123)
    for re, im, freqs in [(er, ei, modes), (mr, mi, [(0, 0)]+[(u, v)
            for u in range(3) for v in range(-2, 3) if u > 0 or v > 0])]:
        for u, v in freqs:
            a = rng.integers(-1000, 1001, size=re.shape[:-2])
            b = rng.integers(-1000, 1001, size=re.shape[:-2]) if u or v else 0
            re[..., u, v] = re[..., -u, -v] = a
            im[..., u, v], im[..., -u, -v] = b, -b
    got = material_gram(er, ei, mr, mi, 10**16)
    freqs = modes+[(-u, -v) for u, v in modes if u or v]
    for i in range(6):
        for j in range(i, 6):
            total = 0
            for h, a in enumerate(PAIRS):
                for l, b in enumerate(PAIRS):
                    k = COMPONENT[tuple(sorted(a+b))]
                    for u, v in freqs:
                        x, y = int(er[i, h, u, v]), int(ei[i, h, u, v])
                        for s, t in freqs:
                            c, d = int(er[j, l, s, t]), int(ei[j, l, s, t])
                            f, g = int(mr[k, -u-s, -v-t]), int(mi[k, -u-s, -v-t])
                            total += (x*c-y*d)*f-(x*d+y*c)*g
            assert got[i, j] == total
    print('All 21 entries agree with direct integer convolution.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('trial', type=Path, nargs='?')
    ap.add_argument('--normal', type=int, nargs=3)
    ap.add_argument('--check-example', action='store_true')
    args = ap.parse_args()
    if args.check_example:
        check_example()
        sys.exit(0)
    if args.trial is None:
        ap.error('supply a trial file')
    trial = json.loads(args.trial.read_text())
    tex = json.loads((args.trial.parent/trial['texture']).read_text())
    n = args.normal or trial.get('root_normal') or tex.get('reset_normal') or [1, -1, -1]
    upper, center, error = majorant(tex, trial)
    tr = sum(w*center[i, i] for i, w in enumerate(MULT))/10
    allowance = sum(w*error[i] for i, w in enumerate(MULT))/10
    print(f'six-trial trace / 10 in [{math.floor((tr-allowance)*10**12)}, {math.ceil((tr+allowance)*10**12)}] / 10^12')
    print(f'coarse normal {n}, physical minimum shear <= {int(shear_root(upper,n)*10**12)}/10^12')
