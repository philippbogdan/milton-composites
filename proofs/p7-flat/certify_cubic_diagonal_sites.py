# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy>=1.24", "python-flint==0.9.0"]
# ///
"""Test a single eight-point cubic orbit by a continuum of periodic obstacles.

Pass the compiled cubic_site_grid solver to reproduce the grids, or a directory
of previously generated simple128_{outer,0,...,20}.bin files to check them.
"""

import argparse
import subprocess
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from certify_fcc_cavity_counts import SCALE, Chamber, continuum_errors, upper_radius
from check_cubic_obstacle_grid import fraction_bounds

N = 128
UNIT = 10**11
SUBDIVISIONS = 256
POINTS = [(26, j, j) for j in range(27)] + [(26, j, 0) for j in range(1, 27)]
POINTS += [(23, 22, 0), (24, 21, 0), (32, 0, 0), (32, 32, 0), (32, 32, 32)]


def box(a, b, factor_lo, factor_hi):
    """The product of two rational intervals, for either sign of the inputs."""
    products = [v * s for v in (a, b) for s in (factor_lo, factor_hi)]
    return min(products), max(products)


def read_observations(path, index, fractions, rho):
    grid = Chamber(path, fcc=False)
    assert grid.n == N
    site = Fraction(0 if index is None else index, 64)
    site_index = int(2 * N * site)
    assert site_index == 2 * N * site
    residual = grid.residual(*fractions, site_index=site_index)
    below, above = continuum_errors(N, residual, fractions)
    if index is None:
        radius = upper_radius(grid, 2, below)
        assert 2 * radius**2 < Fraction(45, 64) ** 2
        assert (2 + fractions[1]) / 6 < Fraction(26, 64)
    s_lo, s_hi = (1 - fractions[1]) / 3, (1 - fractions[0]) / 3
    lo, hi = [], []
    for xyz in POINTS:
        assert xyz[0] >= 26 or xyz[0] + xyz[1] >= 45
        p = [Fraction(x, 64) for x in xyz]
        ii = [int(x * 2 * N) for x in p]
        idx, _ = grid.fold(*ii)
        stored_gap = Fraction(int(grid.values[idx]), 24 * N * N * SCALE)
        quadratic = sum(x * x / 2 - site * x for x in p)
        lower, upper = box(quadratic, quadratic, s_lo, s_hi)
        lower, upper = lower - stored_gap - above, upper - stored_gap + below
        if index is None:
            lower, upper = box(lower, upper, *rho)
        lo.append((UNIT * lower).__floor__())
        hi.append((UNIT * upper).__ceil__())
    # Subsequent integer interpolation only multiplies these endpoints or
    # their differences by integers at most 2*SUBDIVISIONS.
    assert max(max(map(abs, lo)), max(map(abs, hi))) < 10**12
    return np.array(lo, dtype=np.int64), np.array(hi, dtype=np.int64)


def test_intervals(lower, upper, target, hmax, lipschitz):
    # Integer coordinate z=2*SUBDIVISIONS*64*h. In this coordinate the
    # midpoint of each tested interval is odd and its half-width is one.
    den = 2 * SUBDIVISIONS
    last = (64 * SUBDIVISIONS * hmax).__ceil__()
    lip_unit = (UNIT * lipschitz / (64 * den)).__ceil__()
    smallest = UNIT
    failed = []
    for t in range(last):
        x = 2 * t + 1
        i, r = divmod(x, den)
        j = i + 1
        low = ((den - r) * lower[i] + r * lower[j]) // den
        # All affine scores have slope in [-lipschitz,0].
        high = np.minimum(upper[i], upper[j] + (den - r) * lip_unit)
        # Slopes of secants of a concave function decrease from left to right.
        for k in range(i):
            high = np.minimum(
                high, upper[i] - (r * (lower[k] - upper[i])) // ((i - k) * den)
            )
        for k in range(j + 1, len(upper)):
            high = np.minimum(
                high, upper[j] - ((den - r) * (lower[k] - upper[j])) // ((k - j) * den)
            )
        assert np.all(low <= high)
        # A constant difference would have zero oscillation over the points.
        gap = int((low - target[1]).max() - (high - target[0]).min()) - lip_unit
        smallest = min(smallest, gap)
        if gap <= 0:
            failed.append(x / (64 * den))
    if failed:
        raise ArithmeticError(
            f"Unresolved sites between {min(failed):.6f} and "
            f"{max(failed):.6f}; minimum bound {smallest / UNIT:.7g}."
        )
    print(
        f"All allowable site positions covered by {last} intervals "
        f"through {Fraction(last, 64 * SUBDIVISIONS)}."
    )
    print(
        f"Minimum certified oscillation over observations >= "
        f"{Fraction(smallest, UNIT)} ({smallest / UNIT:.7g})."
    )


def certify(directory, solver=None):
    b = fraction_bounds()
    v = tuple(t - Fraction(1, 4) for t in b)
    rho = (1 - Fraction(1, 4) / b[0], 1 - Fraction(1, 4) / b[1])
    hmax = ((1 - rho[0]) / (1 - v[1])) * (2 + b[1]) / 6
    assert hmax < Fraction(19, 64)
    lower, upper = [], []
    for i in [None, *range(21)]:
        key = "outer" if i is None else str(i)
        path = directory / f"simple128_{key}.bin"
        if solver is not None:
            site = "simple-outer" if i is None else str(i / 64)
            subprocess.run([str(solver), str(N), str(path), site], check=True)
        value = read_observations(path, i, b if i is None else v, rho)
        if i is None:
            target = value
        else:
            lower.append(value[0])
            upper.append(value[1])
        if solver is not None:
            path.unlink()
    test_intervals(lower, upper, target, hmax, (1 - v[0]) / 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    source = parser.parse_args().source.resolve()
    if source.is_dir():
        certify(source)
    else:
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as folder:
            certify(Path(folder), source)
