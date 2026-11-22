"""Verify an integer-specified laminate's archived binary64 stiffness pencil.

The verification uses rational tree probabilities, integer square roots for
the field entries, and exact integer Gram products. NumPy is only an array
container for those products and for reading the archived float centres.
"""
import argparse
from fractions import Fraction
import json
from math import isqrt, nextafter, inf
from pathlib import Path

import numpy as np


DENOMINATOR = 10**10


def fixed_sqrt(squared, bits):
    """Floor of 2**bits times the square root of an exact nonnegative value."""
    return isqrt((squared.numerator << (2*bits)) // squared.denominator)


def field_entries(frac, normal, bits):
    splits = [Fraction(int(f), DENOMINATOR) for f in frac]
    if any(not 0 < f < 1 for f in splits):
        raise ValueError("positive weights required at each node")
    nodes = len(splits)
    prob = [Fraction(1)] * (2*nodes+1)
    for j, f in enumerate(splits):
        prob[2*j+1] = prob[j]*f
        prob[2*j+2] = prob[j]*(1-f)
    gx = np.zeros((nodes+1, nodes+2), dtype=object)
    gy = gx.copy()
    for leaf in range(nodes+1):
        child = nodes+leaf
        mass = prob[child]
        gx[leaf,-2] = gy[leaf,-1] = fixed_sqrt(mass, bits)
        while child:
            j = (child-1)//2
            sign = 1 if child == 2*j+1 else -1
            sibling = (1-splits[j]) if sign == 1 else splits[j]
            x, y = (int(q) for q in normal[j])
            norm_sq = x*x+y*y
            if not norm_sq:
                raise ValueError("a node has zero normal")
            factor = mass*sibling / (prob[child]*norm_sq)
            for val, arr in ((x, gx), (y, gy)):
                raw = fixed_sqrt(factor*(val*val), bits)
                arr[leaf,j] = sign * (raw if val>=0 else -raw)
            child = j
    return gx, gy


def centre_difference(gram, centre, bits):
    """Exact row/column bound for gram/2**(2*bits) minus a binary64 matrix."""
    n = centre.shape[0]
    binary = [float(value).as_integer_ratio() for value in centre.ravel()]
    power = max(2*bits, max(den.bit_length()-1 for _, den in binary))
    stored = [num << (power+1-den.bit_length()) for num, den in binary]
    delta = np.abs(gram*(1 << (power-2*bits)) - np.array(stored, dtype=object).reshape(n,n))
    size = max(delta.sum(axis=0).max(), delta.sum(axis=1).max())
    return Fraction(int(size), 1 << power)


def upward(value):
    return nextafter(float(value), inf)


def certify(archive, bits=84):
    if not 10 <= bits <= 256:
        raise ValueError("unsupported number of fixed-point bits")
    coeff = archive["coeff"]
    n = len(archive["frac"])
    if coeff.dtype != np.float64 or coeff.shape != (6, n+2, n+2):
        raise ValueError("unexpected packed coefficient dimensions or precision")
    if not np.isfinite(coeff).all():
        raise ValueError("a centre contains a nonfinite value")
    gx, gy = field_entries(archive["frac"], archive["normal"], bits)
    # Orthogonality of tree Haar increments and their two mean columns
    # gives Gx.T Gx + Gy.T Gy = I in exact arithmetic, across all leaves.
    # Each phase-restricted exact X and Y therefore has operator norm <= 1.
    # Each fixed-point entry errs by < 2^-bits, whence ||dX|| <= (n+2)*2^-bits.
    delta = Fraction(n+2, 1 << bits)
    gram_radius = 2*delta + delta**2
    radii = []
    for phase in range(2):
        x, y = gx[phase::2], gy[phase::2]
        xy = x.T @ y
        for k, gram in enumerate((x.T@x, xy+xy.T, y.T@y)):
            rounding = centre_difference(gram, coeff[3*phase+k], bits)
            radii.append(rounding + (2 if k==1 else 1)*gram_radius)
    return dict(bits=bits, internal_nodes=n, leaves=n+1, reference_lower=1,
                coeff_radii=[upward(e) for e in radii],
                coefficient_radius=upward(sum(radii)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("model", type=Path)
    parser.add_argument("--bits", type=int, default=84)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = certify(np.load(args.model), args.bits)
    print(json.dumps(result, indent=2))
    if args.out:
        args.out.write_text(json.dumps(result, indent=2)+"\n")
