"""Integer certificate for the maximum eigenvalue of a normalized spin polynomial.

Input NPZ arrays are exp[N,6] and complex-binary64 coeff[N,3], packed xx,xy,yy.
All certificate arithmetic after input quantization is integer, including the
checks on the starting approximations. The output numerator certifies an upper
bound with the displayed power-of-two denominator.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import comb
from pathlib import Path

import numpy as np


BITS = 40
Q = 1 << BITS
W = 1 << 21
TW = 1 << 21
MAX = (1 << 63)-1


def ceildiv(n, d):
    return (n+d-1)//d


def rounded_dot(a, b):
    # Bound every partial signed sum, even if the BLAS sums in any order.
    n = a.shape[-1]
    if int(np.max(np.abs(a)))*int(np.max(np.abs(b)))*n+W//2 > MAX:
        raise OverflowError("Bernstein integer dot product")
    return ((a @ b)+W//2)//W


def quantized_input(exp, coeff):
    raw = np.stack((coeff.real, coeff.imag), axis=-1).reshape(-1, 6)
    if not np.isfinite(raw).all() or np.max(abs(raw)) >= 1000:
        raise ValueError("invalid coefficient")
    q = np.rint(np.ldexp(raw, BITS)).astype(np.int64)
    for z, y in zip(raw.flat, q.flat):
        n, d = float(z).as_integer_ratio()
        if 2*abs(n*Q-int(y)*d) > d:
            raise ArithmeticError("coefficient quantization")
    l1 = sum(map(int, np.abs(q).flat))
    if l1 > MAX//32:
        raise OverflowError("input l1 sum")
    # Input rounding, at most 3N units per matrix polynomial. Rounded
    # segment and triangle weights are in [0,1] and each has error
    # <=1/(2W), giving another l1/W units. Rounding either intermediate
    # Bernstein dot costs <=1/2 unit per real component. There are at
    # most N (frequency,segment-monomial) groups and N frequencies, so
    # the six real components account for at most another 6N units.
    return q, 9*len(exp)+ceildiv(l1, W)


def radial_weights(deg, indices, powers):
    result = np.empty((len(indices), len(powers)), dtype=np.int64)
    for t, (i, j) in enumerate(powers):
        i, j = int(i), int(j)
        den = comb(deg, i+j)*comb(i+j, i)
        for row, (h, k) in enumerate(indices):
            num = comb(h, i)*comb(k, j)
            result[row, t] = (2*W*num+den)//(2*den)
    return result


def blocks(exp, q, page, deg):
    if page//2:
        exp = exp[:, [3, 4, 5, 0, 1, 2]]
    if page%2:
        q = q*(1-2*(exp[:, 3, None]%2))
    left = np.stack((exp[:, 0], exp[:, 1]+exp[:, 2]), axis=1)
    right = np.stack((exp[:, 3], exp[:, 4]+exp[:, 5]), axis=1)
    mode = np.stack((exp[:, 1]-exp[:, 2], exp[:, 4]-exp[:, 5]), axis=1)
    pl, il = np.unique(left, axis=0, return_inverse=True)
    pr, ir = np.unique(right, axis=0, return_inverse=True)
    modes, im = np.unique(mode, axis=0, return_inverse=True)
    segment = [(i, deg-i) for i in range(deg+1)]
    triangle = [(i, j) for i in range(deg+1) for j in range(deg+1-i)]
    wl = radial_weights(deg, segment, pl)
    wr = radial_weights(deg, triangle, pr)
    order = np.argsort(im)
    bounds = np.r_[0, np.cumsum(np.bincount(im))]
    result = []
    for start, stop in zip(bounds[:-1], bounds[1:]):
        rows = order[start:stop]
        l, m = np.unique(il[rows], return_inverse=True)
        r, n = np.unique(ir[rows], return_inverse=True)
        arr = np.zeros((len(l), len(r), 6), dtype=np.int64)
        np.add.at(arr, (m, n), q[rows])  # bounded by input l1
        part = np.empty((len(l), len(triangle), 6), dtype=np.int64)
        for e in range(6):
            part[:, :, e] = rounded_dot(arr[:, :, e], wr[:, r].T)
        result.append((wl[:, l], part.reshape(len(l), -1)))
    return modes, result, triangle


@lru_cache(None)
def twiddles(M):
    # The Taylor remainders on [0,pi] are bounded by 4^43/43!<10^-25;
    # replacing pi by this lower endpoint adds less than 10^-20.
    lo = Fraction(314159265358979323846, 10**20)
    # Verify the decimal endpoint by Machin's identity and alternating
    # arctangent sums. Twenty terms give a lower sum in each case.
    def arctan_bounds(q):
        lower = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(20))
        return lower, lower + Fraction(1, 41*q**41)
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    if not (lo < 16*a-4*d and 16*b-4*c < lo+Fraction(1,10**20)):
        raise ArithmeticError("pi enclosure")
    vals = []
    for j in range(M//2):
        x = 2*j*lo/M
        sn, cn = x, Fraction(1)
        s, c = Fraction(0), Fraction(0)
        for k in range(22):
            s += sn
            c += cn
            sn *= -x*x/((2*k+2)*(2*k+3))
            cn *= -x*x/((2*k+1)*(2*k+2))
        vals.append((round(c*TW), round(s*TW)))
    # Each component error <=1/(2TW)+10^-20+10^-25<1/TW. Every complex
    # twiddle has error <=2/TW and modulus <=1+2/TW.
    return np.array(vals, dtype=np.int64)


def fft(re, im, axis, reverse, tw):
    M = len(reverse)
    re = np.take(np.swapaxes(re, axis, -1), reverse, axis=-1)
    im = np.take(np.swapaxes(im, axis, -1), reverse, axis=-1)
    size = 2
    while size <= M:
        half = size//2
        a = re.reshape(*re.shape[:-1], M//size, size)
        b = im.reshape(*im.shape[:-1], M//size, size)
        ar, ai = a[..., :half].copy(), b[..., :half].copy()
        oddr, oddi = a[..., half:], b[..., half:]
        c, s = tw[::M//size].T
        zr = (oddr*c-oddi*s+TW//2)//TW
        zi = (oddi*c+oddr*s+TW//2)//TW
        a[..., :half], a[..., half:] = ar+zr, ar-zr
        b[..., :half], b[..., half:] = ai+zi, ai-zi
        size *= 2
    return np.swapaxes(re, axis, -1), np.swapaxes(im, axis, -1)


def eig_upper(mats):
    # Work in integer units. Rounding down each entry by less than
    # scale gives a symmetric operator error at most 2*scale.
    shift = max(0, int(np.max(abs(mats))).bit_length()-27)
    vals = mats >> shift
    a, b, c = vals[:, 0], vals[:, 1], vals[:, 2]
    name = (a-c)**2+4*b*b
    # Float sqrt only guesses a ceiling. Check the desired inequality
    # in exact integers. The size restriction gives name < 2^57.
    sqrt = np.sqrt(name.astype(np.float64)).astype(np.int64)
    if np.any(sqrt < 0) or int(sqrt.max()) >= (1 << 30):
        raise ArithmeticError("invalid square root guess")
    sqrt += sqrt*sqrt < name
    if np.any(sqrt*sqrt < name):
        raise ArithmeticError("integer square root inequality")
    vals = ceildiv(a+c+sqrt, 2).reshape(len(a), -1).max(axis=1)
    return (vals << shift)+(2 << shift if shift else 0)


def angular_bound(c, modes, M):
    mu, nu = modes.T
    levels = (M-1).bit_length()
    stages = 2*levels
    source = np.abs(c)
    # Establish safety of subsequent unsigned and butterfly partial sums.
    # The l1 input bound and the two small dot roundings bound each
    # individual c in magnitude; use a Python integer for this coarse test.
    if int(source.max())*int(source.shape[1])*6 > MAX//(8*(1+int(np.max(mu*mu+nu*nu)))):
        raise OverflowError("frequency sums")
    l1 = source.sum(axis=(1, 2))
    maxnorm = int(l1.max())
    # At any FFT stage every term traces to a binary subtree. The sum
    # of initial magnitudes in that subtree is <= maxnorm, at most M^2
    # products round by <= 1 complex unit, and each path has at most
    # stages twiddles. (1+2/TW)^stages <= 1+4*stages/TW < 2 here.
    if 4*stages >= TW or 4*TW*(maxnorm+M*M)+TW > MAX:
        raise OverflowError("FFT integer products")
    ar = np.zeros((len(c), 3, M, M), dtype=np.int64)
    ai = np.zeros_like(ar)
    ar[:, :, mu%M, nu%M] = c[:, :, 0::2].transpose(0, 2, 1)
    ai[:, :, mu%M, nu%M] = c[:, :, 1::2].transpose(0, 2, 1)
    rev = [int(f"{i:0{levels}b}"[::-1], 2) for i in range(M)]
    tw = twiddles(M)
    ar, ai = fft(ar, ai, -1, rev, tw)
    ar, ai = fft(ar, ai, -2, rev, tw)
    grid = eig_upper(ar)
    # For each packed component bound all twiddle product perturbations
    # by ((1+2/TW)^stages-1) times its input l1, and all rounds by
    # 2M^2 units. The packed-entry l1 controls symmetric operator norm.
    fft_pad = ceildiv(4*stages*l1, TW)+6*M*M
    mag = source[:, :, 0::2]+source[:, :, 1::2]
    norm = np.maximum(mag[:, :, 0], mag[:, :, 2])+mag[:, :, 1]
    # Twice linear interpolation on a 2pi/M grid costs at most
    # (pi^2/(2M^2)) sum (mu^2+nu^2)||C_mu,nu||. Use pi^2/2<5.
    interp = ceildiv(5*(norm @ (mu*mu+nu*nu)), M*M)
    return grid, fft_pad, interp


def certify(exp, q, radial_err, page, degree, angular, batch):
    modes, pieces, triangle = blocks(exp, q, page, degree)
    if 2*int(abs(modes).max()) >= angular:
        raise ValueError("angular grid must exceed twice the largest frequency")
    best = None
    for i in range(degree+1):
        c = np.empty((len(triangle), len(modes), 6), dtype=np.int64)
        for k, (line, part) in enumerate(pieces):
            c[:, k, :] = rounded_dot(line[i:i+1], part).reshape(-1, 6)
        for start in range(0, len(triangle), batch):
            grid, fft_pad, interp = angular_bound(c[start:start+batch], modes, angular)
            total = grid+fft_pad+interp+radial_err
            j = int(np.argmax(total))
            if best is None or total[j] > best["numerator"]:
                best = dict(page=page, numerator=int(total[j]), denominator=Q,
                            grid=int(grid[j]), fft=int(fft_pad[j]), angular=int(interp[j]),
                            radial=radial_err, indices=[i, *triangle[start+j]])
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--angular", type=int, default=64)
    parser.add_argument("--radial", type=int)
    parser.add_argument("--batch", type=int, default=24)
    parser.add_argument("--page", type=int, choices=range(4), action="append")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    z = np.load(args.input)
    e = np.asarray(z["exp"], dtype=np.int64)
    coeff = np.asarray(z["coeff"], dtype=np.complex128)
    if e.shape != (len(coeff), 6) or coeff.shape[1:] != (3,) or np.min(e) < 0:
        raise ValueError("invalid coefficient file")
    degree = int(e.sum(axis=1).max())
    rad, M = args.radial or degree, args.angular
    if rad < degree or M < 2 or M & (M-1) or M > 1024 or args.batch < 1:
        raise ValueError("invalid grid sizes")
    q, radial_err = quantized_input(e, coeff)
    answers = []
    for page in args.page or range(4):
        result = certify(e, q, radial_err, page, rad, M, args.batch)
        answers.append(result)
        print(json.dumps(result), flush=True)
    numerator = max(a["numerator"] for a in answers)
    out = dict(numerator=numerator, denominator=Q, upper=numerator/Q,
               degree=degree, radial=rad, angular=M, pages=answers)
    if args.out:
        args.out.write_text(json.dumps(out, indent=2)+"\n")
    print(json.dumps({k: v for k, v in out.items() if k != "pages"}), flush=True)


if __name__ == "__main__":
    main()
