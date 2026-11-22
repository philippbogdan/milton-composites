# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy>=1.24", "python-flint==0.9.0"]
# ///
"""Certify three FCC outer radii from the folded conventional-cube obstacle grid."""

import argparse
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

from check_cubic_obstacle_grid import fraction_bounds, root_bounds

SCALE = 1 << 32


class Chamber:
    def __init__(self, path, fcc=True, face_sites=False, bcc=False):
        with path.open("rb") as stream:
            self.n = int(np.fromfile(stream, dtype="=i4", count=1)[0])
        n = self.n
        if not 16 <= n <= 1024 or n & (n - 1):
            raise ValueError("Expected a power-of-two half-cube mesh.")
        self.fcc = fcc and not bcc
        self.bcc = bcc
        self.face_sites = face_sites
        j = np.arange((n // 2 if self.fcc or bcc else n) + 1, dtype=np.int64)
        self.row = np.r_[0, np.cumsum((n - (1 + self.fcc) * j + 1) * (j + 1))]
        if path.stat().st_size != 4 + 8 * self.row[-1]:
            raise ValueError("The chamber grid has the wrong length.")
        values = np.memmap(path, dtype="=f8", mode="r", offset=4)
        if not np.all((0 <= values) & (values <= 3 * n * n)):
            raise ValueError("The comparison requires bounded nonnegative nodal data.")
        self.values = np.rint(values * SCALE).astype(np.int64)

    def squared_distance(self, i, j, k, site_index):
        if self.bcc:
            n = self.n
            return np.minimum(i*i + j*j + k*k, (n-i)**2 + (n-j)**2 + (n-k)**2)
        short = 0 if self.face_sites else site_index
        return (i-site_index)**2 + (j-site_index)**2 + (k-short)**2

    def fold(self, x, y, z, site_index=0):
        n = self.n
        a = np.stack(np.broadcast_arrays(x, y, z))
        a = np.abs((a + n) % (2 * n) - n)
        a.sort(axis=0)
        k, j, i = a
        if self.fcc:
            other = i + j > n
            u = np.where(other, n - j, i)
            v = np.where(other, n - i, j)
            a = np.stack((u, v, k))
            a.sort(axis=0)
            k, j, i = a
        elif self.bcc:
            other = (2*j > n) | ((2*j == n) & (i+k > n))
            i, j, k = np.where(other, n-k, i), np.where(other, n-j, j), np.where(other, n-i, k)
        return self.row[j] + (i-j)*(j+1) + k, self.squared_distance(i, j, k, site_index)

    def residual(self, b_lo, b_hi, site_index=0):
        n = self.n
        # S lies between -6 and 18n^2; a residue is evaluated exactly at
        # both rational endpoints. Lookup only the distinct seam values.
        ghosts = {}
        max_error = 0
        for j in range(len(self.row) - 1):
            i = np.arange(j, n - self.fcc * j + 1)[:, None]
            k = np.arange(j + 1)[None, :]
            ids = self.row[j] + (i - j) * (j + 1) + k
            rhs = np.zeros_like(ids)
            s = 6 * self.squared_distance(i, j, k, site_index)
            for dx, dy, dz in (
                (-1, 0, 0),
                (1, 0, 0),
                (0, -1, 0),
                (0, 1, 0),
                (0, 0, -1),
                (0, 0, 1),
            ):
                nb, sq = self.fold(i + dx, j + dy, k + dz, site_index)
                rhs += self.values[nb]
                s -= sq
            for term in np.unique(s):
                term = int(term)
                if term not in ghosts:
                    g = [SCALE * (term - b * (term + 6)) for b in (b_lo, b_hi)]
                    ghosts[term] = min(g).__floor__(), max(g).__ceil__()
                hit = s == term
                for bound in ghosts[term]:
                    err = 6 * self.values[ids[hit]] - np.maximum(0, rhs[hit] + bound)
                    max_error = max(max_error, int(np.abs(err).max()))
        return Fraction(max_error, 6 * SCALE)


def continuum_errors(n, residual, fractions=None):
    b_lo, b_hi = fractions if fractions is not None else fraction_bounds()
    h2 = Fraction(1, 4 * n * n)
    if residual >= b_lo / 2:
        raise ValueError("Discrete residual too large.")
    eta = residual / (b_lo - residual)
    # V0=(1-b)|index|^2-D0 satisfies |V0|<3n^2. The comparison
    # shifts eta*(V0+4n^2) therefore cost at most 7n^2 eta in D.
    grid_error = 7 * n * n * eta * h2 / 6
    m = 2 + 3 * b_hi / (1 - b_hi)
    log_hi = (12 * n * n).bit_length() * Fraction(7, 10)
    green = m * h2 * (Fraction(1, 2) + log_hi / 2 + Fraction(1, 50))
    common = grid_error + (1 - b_lo) / 3 * (green + 3 * m * h2 / 8)
    upper = common + (1 - b_lo) * h2 / 8
    lower = common + (1 - b_lo) * (m + 1) * h2
    return lower, upper


def upper_radius(grid, dims, error):
    n = grid.n
    h = Fraction(1, 2 * n)
    hi = root_bounds(Fraction(dims))[1]
    limit = n if dims == 1 or not grid.fcc else n // 2
    bound = hi * limit * h
    for i in range(1, limit + 1):
        xyz = (i, i if dims >= 2 else 0, i if dims == 3 else 0)
        idx, _ = grid.fold(*xyz)
        w = Fraction(int(grid.values[idx]), SCALE) * h * h / 6 - error
        if w > 0:
            bound = min(bound, i * h * hi - root_bounds(2 * w)[0])
    return bound


def sphere_offsets(radius, patches=56):
    """Integer-grid vertices enclosing each equal-area spherical patch."""
    cells = []
    for i in range(patches):
        t = arb(-1) + (arb(2 * i + 1, 1) / patches)
        transverse = (1 - t * t).nonnegative_part().sqrt()
        for j in range(2 * patches):
            phi = arb.pi() * arb(2 * j + 1, 1) / (2 * patches)
            sin, cos = phi.sin_cos()
            bounds = []
            for v in (transverse * cos, transverse * sin, t):
                v *= radius
                bounds.append(
                    range(
                        int(v.lower().floor().unique_fmpz()),
                        int(v.upper().ceil().unique_fmpz()) + 1,
                    )
                )
            cells.append(
                [(x, y, z) for x in bounds[0] for y in bounds[1] for z in bounds[2]]
            )
    lengths = np.array([len(c) for c in cells])
    offsets = np.array([xyz for c in cells for xyz in c], dtype=np.int64)
    return offsets.T, np.r_[0, np.cumsum(lengths)[:-1]]


def lower_radius(grid, dims, error, target, center, radius):
    # A symmetry axis supplies a supporting plane perpendicular to it.
    # Each successful sphere forces some contact on the far side of target.
    h = Fraction(1, 2 * grid.n)
    root_lo, _ = root_bounds(Fraction(dims))
    low = h * (center * root_lo - radius)
    assert low > target
    base = [center if i < dims else 0 for i in range(3)]
    offsets, starts = sphere_offsets(radius)
    q = offsets + np.array(base)[:, None]
    assert np.max(np.sort(abs(q), axis=0)[-2:].sum(axis=0)) <= grid.n
    idx, _ = grid.fold(*q)
    maxima = np.maximum.reduceat(grid.values[idx], starts)
    mean = Fraction(int(maxima.sum()), len(starts) * SCALE) * h * h / 6 + error
    assert mean < radius * radius * h * h / 6
    return low


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path)
    args = parser.parse_args()
    ctx.prec = 112
    grid = Chamber(args.grid)
    if grid.n != 512:
        raise ValueError("The two test spheres use the 512-interval FCC mesh.")
    eps = grid.residual(*fraction_bounds())
    below, above = continuum_errors(grid.n, eps)
    print(
        f"Scaled nodal residual <= {float(eps):.3g}; lower/upper potential errors "
        f"{float(below):.3g}, {float(above):.3g}",
        flush=True,
    )
    upper = upper_radius(grid, 2, below)
    print(f"R110 < {(10**7 * upper).__ceil__() / 10**7:.7f}", flush=True)
    # Conventional cube side is one. Keep the lower-radius checks independent
    # of the printed rounding of R110.
    for dims, center in ((1, 320), (3, 173)):
        radius = 8
        lower = lower_radius(grid, dims, above, upper, center, radius)
        print(
            f"R{('100' if dims == 1 else '111')} >= "
            f"{(10**7 * lower).__floor__() / 10**7:.7f} "
            f"(sphere at index {center}, radius {radius} mesh steps)",
            flush=True,
        )


if __name__ == "__main__":
    main()
