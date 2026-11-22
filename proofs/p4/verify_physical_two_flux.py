"""Certify the ratio-25 scalar score from integer potential and face-flux trials."""

import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np


REFERENCE = Fraction(4321, 16250)
CUTOFF_COST = Fraction(102, 10**7)


def check_flux(flux):
    divergence = np.zeros(flux.shape[:3]+(3,), dtype=object)
    for i in range(3):
        outgoing = flux[..., i, :].astype(object)
        divergence += outgoing-np.roll(outgoing, 1, axis=i)
    if np.any(divergence):
        raise ValueError("Face flux must have exactly zero discrete divergence for every loading")


def cell_costs(potential, flux_h, flux_l, denominator):
    """Return the integer integrated costs on each voxel and their common divisor."""
    shape = potential.shape[:3]
    if (len(shape) != 3 or len(set(shape)) != 1 or shape[0] == 0 or shape[0] % 2
            or potential.shape != shape+(3,) or flux_h.shape != shape+(3, 3)
            or flux_l.shape != flux_h.shape or denominator <= 0):
        raise ValueError("Expected an even cubic mesh, three potential loadings and two flux matrices")
    if any(not np.issubdtype(a.dtype, np.integer) for a in (potential, flux_h, flux_l)):
        raise ValueError("All trial entries must be integers")
    for flux in (flux_h, flux_l):
        check_flux(flux)
    n = shape[0]
    first = np.zeros(n**3, dtype=object)
    second = np.zeros(n**3, dtype=object)
    # The normalized local L2 costs share this denominator before averaging cells.
    divisor = 25*144*(130*denominator)**2
    for start in range(0, n**3, 16384):
        batch = slice(start, min(start+16384, n**3))
        coords = np.array(np.unravel_index(np.arange(batch.start, batch.stop), shape))
        for i in range(3):
            transverse = [j for j in range(3) if j != i]
            previous = coords.copy()
            previous[i] = (previous[i]-1) % n
            for j in range(3):
                diagonal = int(i == j)*denominator
                u = []
                for offsets in product((0, 1), repeat=2):
                    corner = coords.copy()
                    for k, off in zip(transverse, offsets):
                        corner[k] = (corner[k]+off) % n
                    left = potential[tuple(corner)+(j,)].astype(object)
                    corner[i] = (corner[i]+1) % n
                    right = potential[tuple(corner)+(j,)].astype(object)
                    u.append(29*diagonal+130*(right-left))
                u_sum = sum(u)
                v_sum = 4*130*diagonal-u_sum
                # Nonconstant transverse modes are opposite for U and V.
                transverse_cost = (3*(u[0]+u[1]-u[2]-u[3])**2
                                   +3*(u[0]-u[1]+u[2]-u[3])**2
                                   +(u[0]-u[1]-u[2]+u[3])**2)

                def mismatch(total, faces, multiplier):
                    left = 130*faces[tuple(previous)+(i, j)].astype(object)
                    right = 130*faces[tuple(coords)+(i, j)].astype(object)
                    return (9*(total-2*multiplier*(left+right))**2+transverse_cost
                            +12*(multiplier*(right-left))**2)

                first[batch] += 25*mismatch(u_sum, flux_h, 1)+mismatch(v_sum, flux_l, 25)
                second[batch] += mismatch(u_sum, flux_h, 25)+25*mismatch(v_sum, flux_l, 1)
    return first.reshape(shape), second.reshape(shape), divisor


def certificate(costs, mask=None):
    first, second, divisor = costs
    if mask is None:
        rank = np.argsort((first-second).ravel(), kind="stable")
        mask = np.zeros(first.size, dtype=bool)
        mask[rank[:first.size//2]] = True
        mask = mask.reshape(first.shape)
    if mask.shape != first.shape or not np.all((mask == 0) | (mask == 1)):
        raise ValueError("The phase mask must be binary on the trial mesh")
    mask = mask.astype(bool)
    if 2*int(mask.sum()) != mask.size:
        raise ValueError("The phase volume must be exactly one half")
    total = int(np.sum(first[mask])+np.sum(second[~mask]))
    cost = Fraction(total, divisor*mask.size)
    return cost, REFERENCE-cost/3, mask


def controls():
    alpha, beta = Fraction(29, 130), Fraction(101, 130)
    k, b, a = Fraction(26, 25), Fraction(24, 25), Fraction(1, 24)
    assert (3*k/2*(alpha**2+beta**2)-b**2/(4*k))/3 == REFERENCE
    assert alpha+beta == 1 and b/k == Fraction(12, 13)
    assert b/(3*(1+2*a))*a*(1+a) == Fraction(1, 78)
    assert b/(3*(1+2*a)) == Fraction(96, 325)
    assert b*(1+2*a)/12 == Fraction(13, 150)
    eta = Fraction(1, 50)
    line_constant = (Fraction(1, 6)-4*eta**3/3)/3
    assert line_constant == Fraction(868, 15625)
    # Archimedean rational upper bounds for pi and sqrt(3).
    sqrt3_upper = Fraction(1732051, 10**6)
    assert sqrt3_upper**2 > 3
    derivative_factor = Fraction(355, 339)+2*sqrt3_upper
    for multiplicity, degree in ((1, 535), (2, 1070), (3, 1605)):
        lower = min(eta**2/12, line_constant/((2*degree-1)*derivative_factor))
        assert multiplicity*b**2*lower/k > CUTOFF_COST
    # The reciprocal spectral means obey a quadratic inequality.
    target = Fraction(1, 5)
    limit = 12*(1+2*a)*CUTOFF_COST/(3*b)
    roots = [Fraction(1969536219, 10**10), Fraction(2030740019, 10**10)]
    for p in roots:
        assert (p-target)**2 > limit*(a+p)*(1+a-p)
    def high_reading(p):
        return k/2-b/(12*(a+p))
    def low_reading(p):
        return k/2-b/(12*(1+a-p))
    assert high_reading(roots[0]) > Fraction(1847393, 10**7)
    assert high_reading(roots[1]) < Fraction(1931234, 10**7)
    assert low_reading(roots[1]) > Fraction(4246020, 10**7)
    assert low_reading(roots[0]) < Fraction(4252933, 10**7)

    # In a simple laminate the calibrated primal and true fluxes are explicit.
    n, d = 2, 130*25*13
    shape = (n,)*3
    mask = np.indices(shape)[0] == 0
    phi = np.zeros(shape+(3,), dtype=np.int64)
    phi[1, :, :, 0] = -6*d//13
    high = np.zeros(shape+(3, 3), dtype=np.int64)
    low = np.zeros_like(high)
    high[..., 0, 0], low[..., 0, 0] = 29*d//(130*13), 101*d//(130*13)
    for j in (1, 2):
        high[..., j, j] = np.where(mask, 29*d//130, 29*d//(25*130))
        low[..., j, j] = np.where(mask, 101*d//(25*130), 101*d//130)
    costs = cell_costs(phi, high, low, d)
    cost, score, _ = certificate(costs, mask)
    exact = Fraction(841+10201, 16900)*(Fraction(1, 13)+2*Fraction(13, 25))/3
    assert score == exact and cost == 3*(REFERENCE-exact)
    assert certificate(costs)[0] <= cost

    # Check the mixed transverse and normal terms by independent Simpson integration.
    rng = np.random.default_rng(123)
    phi = rng.integers(-4, 5, size=shape+(3,))
    for faces in (high, low):
        for j in range(3):
            vector = rng.integers(-4, 5, size=shape+(3,))
            for i in range(3):
                k, m = (i+1) % 3, (i+2) % 3
                faces[..., i, j] = (vector[..., m]-np.roll(vector[..., m], 1, k)
                                    -vector[..., k]+np.roll(vector[..., k], 1, m))
    first, second, divisor = cell_costs(phi, high, low, 1)
    at_origin = [Fraction(0), Fraction(0)]
    for loc in product(range(3), repeat=3):
        point = [Fraction(x, 2) for x in loc]
        wt = Fraction(4**loc.count(1), 216)
        for i, j in product(range(3), repeat=2):
            deriv = Fraction(0)
            for c in product((0, 1), repeat=3):
                factor = 2*c[i]-1
                for k in range(3):
                    if i != k:
                        factor *= point[k] if c[k] else 1-point[k]
                deriv += factor*int(phi[c+(j,)])
            u = Fraction(29*int(i == j), 130)+deriv
            v = int(i == j)-u
            pre = tuple(1 if k == i else 0 for k in range(3))
            p, q = [(1-point[i])*int(f[pre+(i, j)])+point[i]*int(f[0, 0, 0, i, j])
                    for f in (high, low)]
            at_origin[0] += wt*((u-p)**2+25*(v/25-q)**2)
            at_origin[1] += wt*(25*(u/25-p)**2+(v-q)**2)
    assert at_origin == [Fraction(arr[0, 0, 0], divisor) for arr in (first, second)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path, nargs="?")
    parser.add_argument("--save-mask", type=Path, help="Save the selected half-volume mask as a NumPy array")
    args = parser.parse_args()
    controls()
    if args.trial is None:
        print("Verified the simple laminate and all local squared-error integrals exactly.")
        return
    with np.load(args.trial, allow_pickle=False) as data:
        d = data["denominator"]
        if d.shape != () or not np.issubdtype(d.dtype, np.integer):
            raise ValueError("denominator must be a positive scalar integer")
        costs = cell_costs(data["potential"], data["flux_h"], data["flux_l"], int(d))
        labels = data["mask"] if "mask" in data else None
    cost, score, mask = certificate(costs, labels)
    if args.save_mask is not None:
        np.save(args.save_mask, mask, allow_pickle=False)
    print("Total squared error", cost)
    print("Certified score lower bound", score, float(score))
    print("Certified unrestricted separation." if cost <= CUTOFF_COST
          else "This trial does not certify separation.")


if __name__ == "__main__":
    main()
