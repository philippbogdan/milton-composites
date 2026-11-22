# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy>=1.26"]
# ///
"""Enclose the exact finite-difference obstacle solution for Fable's cubic grid."""

import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path

import numpy as np


VALUE_SCALE = 1 << 55
BARRIER_SCALE = 1 << 13


def root_bounds(value, scale=10**15):
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    return Fraction(lower, scale), Fraction(lower + 1, scale)


def fraction_bounds():
    root_lo, root_hi = root_bounds(Fraction(17), 10**30)
    b_hi = 832 / (778 + 285 * root_lo)
    b_lo = 832 / (778 + 285 * root_hi)
    return b_lo, b_hi


def ghost_bounds(n):
    b_lo, b_hi = fraction_bounds()
    low = VALUE_SCALE * (1 - b_hi) / (6 * n)
    high = VALUE_SCALE * (1 - b_lo) / (6 * n)
    return low.__floor__(), high.__ceil__()


def barrier_factors(n):
    values = []
    laplacians = []
    for i in range(n + 1):
        value = Fraction(7 * n**3 - 18 * i**2 * n + 12 * i**3, 4 * n**3)
        second = Fraction(-36 * n + 72 * i, n)
        if i == 0:
            second += Fraction(24, n)
        if i == n:
            second -= Fraction(24, n)
        values.append((BARRIER_SCALE * value).__floor__())
        laplacians.append((BARRIER_SCALE * second).__floor__())
    return np.array(values, dtype=np.int64), np.array(laplacians, dtype=np.int64)


def verify(path):
    with path.open("rb") as stream:
        n = int(np.fromfile(stream, dtype="=i4", count=1)[0])
    if not 16 <= n <= 2048 or n & (n - 1):
        raise ValueError("Expected a power-of-two octant grid from 16 to 2048.")
    if path.stat().st_size != 4 + 8 * (n + 1)**3:
        raise ValueError("Grid length does not match its octant size.")
    grid = np.memmap(path, dtype="=f8", mode="r", offset=4, shape=(n + 1,) * 3)
    g_lo, g_hi = ghost_bounds(n)
    h2_scaled = VALUE_SCALE // (4 * n**2)
    factor, dd = barrier_factors(n)
    f_lo = factor[:, None] * factor[None, :]
    f_hi = (factor[:, None] + 1) * (factor[None, :] + 1)
    deriv_product = dd[:, None] * np.where(dd[:, None] < 0, factor + 1, factor)
    side_lo = deriv_product + deriv_product.T
    indices = np.arange(n + 1)
    before = np.abs(indices - 1)
    after = np.minimum(indices + 1, 2 * n - indices - 1)
    faces_yz = (indices[:, None] == n).astype(np.int64) + (indices[None, :] == n)
    max_residual = 0
    min_laplacian = 1000 * BARRIER_SCALE**3

    def plane(i):
        data = grid[i]
        if not np.all((data >= 0) & (data <= 1)):
            raise ValueError("Grid values must be finite and between zero and one.")
        return np.rint(VALUE_SCALE * data).astype(np.int64)

    previous, center, following = plane(1), plane(0), plane(1)
    for i in range(n + 1):
        neighbors = (previous + following + center[before, :] + center[after, :]
                     + center[:, before] + center[:, after])
        faces = faces_yz + int(i == n)
        rhs = neighbors - h2_scaled
        for ghost in (g_lo, g_hi):
            diff = 6 * center - np.maximum(0, rhs + ghost * faces)
            max_residual = max(max_residual, int(np.max(np.abs(diff))))
        active = (center > 0) | (neighbors > 0) | (faces > 0)
        product = f_hi if dd[i] < 0 else f_lo
        lower = dd[i] * product + side_lo * np.where(side_lo < 0, factor[i] + 1, factor[i])
        min_laplacian = min(min_laplacian, int(lower[active].min()))
        if i < n:
            previous, center = center, following
            following = plane(int(after[i + 1]))

    h2 = Fraction(1, 4 * n**2)
    epsilon = Fraction(max_residual, 6 * VALUE_SCALE)
    if min_laplacian < 6 * BARRIER_SCALE**3:
        raise ValueError("The trial grid does not certify the required barrier Laplacian.")
    bound = 6 * epsilon / h2
    if bound >= h2 / 6:
        raise ValueError("The residual is too large for the exact quarter-filling parameter.")
    bound += Fraction(1, 2 * VALUE_SCALE)
    b_lo, b_hi = fraction_bounds()
    curvature = 2 + 3 * b_hi / (1 - b_hi)
    h = Fraction(1, 2 * n)
    log_upper = (6 * n**2).bit_length() * Fraction(7, 10)
    regularization = h2 * (curvature * (1 + log_upper + Fraction(1, 50))
                           + 3 * (curvature + 1) + 3 * curvature / 8)
    continuum_bound = bound + (1 - b_lo) * regularization / 3
    print(f"Octant grid with {n} intervals per coordinate")
    print(f"Residual numerator over 6*2^55: {max_residual}")
    print(f"Barrier Laplacian lower bound: {float(Fraction(min_laplacian, BARRIER_SCALE**3)):.9f}")
    print(f"Grid potential error at most {float(bound):.7g}")
    print(f"Transverse on-axis difference error bound: {float(4 * bound / h2):.7g}")
    print(f"Continuum obstacle potential error bound at grid nodes: {float(continuum_bound):.7g}")
    square_root_lo, square_root_hi = root_bounds(Fraction(2))
    radial_lower = Fraction(4566, 10000)
    face = (2 + b_hi) / 6
    s_lo, s_hi = radial_lower * square_root_lo, radial_lower * square_root_hi
    if 2 * s_hi**3 - 8 * (s_lo - face)**3 >= b_lo:
        raise ValueError("Could not verify the lower radial bound from the volume.")
    if n == 512:
        center_index, radius_cells = 347, 11
        steps = np.arange(-radius_cells - 1, radius_cells + 2)
        a, b_index, c = np.meshgrid(steps, steps, steps[steps >= 0], indexing="ij")
        near = (np.maximum(abs(a) - 1, 0)**2 + np.maximum(abs(b_index) - 1, 0)**2
                + np.maximum(c - 1, 0)**2 <= radius_cells**2)
        values = grid[center_index + a[near], center_index + b_index[near], c[near]]
        max_value = Fraction(float(values.max())) + continuum_bound
        if max_value < radius_cells**2 * h2 / 6:
            radial_lower = max(radial_lower, (square_root_lo * center_index - radius_cells) * h)
    radial_upper = Fraction(1)
    for i in range(1, n + 1):
        w_lo = Fraction(float(grid[i, i, 0])) - continuum_bound
        if w_lo > 0:
            distance_lo, _ = root_bounds(2 * w_lo)
            radial_upper = min(radial_upper, square_root_hi * i * h - distance_lo)
    upper_decimal = (radial_upper * 10**6).__ceil__() / 10**6
    lower_decimal = (radial_lower * 10**6).__floor__() / 10**6
    print(f"Continuum face-diagonal boundary radius: {lower_decimal:.6f} <= r <= {upper_decimal:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path, nargs="+")
    for file_path in parser.parse_args().grid:
        verify(file_path)
