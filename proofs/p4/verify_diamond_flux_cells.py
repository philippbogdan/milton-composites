"""Two physical readings of tetrahedrally symmetric cells built on diamond bonds."""

from fractions import Fraction
from itertools import product

import numpy as np

from verify_voxel import trial_integrals


def tetrahedral_orbits(n):
    remaining = set(product(range(n), repeat=3))
    groups = []
    while remaining:
        p = min(remaining)
        orbit = set()
        for k in range(3):
            a = p[k:] + p[:k]
            for signs in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
                orbit.add(tuple(t if s == 1 else n-1-t for t, s in zip(a, signs)))
        remaining.difference_update(orbit)
        groups.append(np.ravel_multi_index(tuple(zip(*sorted(orbit))), (n,)*3))
    return groups


def diamond_distances(n):
    """Squared periodic distances to the two sites and the bonds, in units of 1/(2n)."""
    assert n % 4 == 0
    xyz = 2*np.indices((n,)*3)+1
    sites = [(0, 0, 0), (0, n, n), (n, 0, n), (n, n, 0)]
    high = 1000*n*n
    site_a, site_b, bond9 = (np.full((n,)*3, high) for _ in range(3))
    for site in sites:
        start = np.array(site)[:, None, None, None]
        for target, shift in ((site_a, 0), (site_b, n//2)):
            sep = (xyz-start-shift+n) % (2*n)-n
            np.minimum(target, (sep**2).sum(axis=0), out=target)
        for direction in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
            v = np.array(direction)[:, None, None, None]
            near = (xyz-start-v*(n//4)+n) % (2*n)-n
            alternate = np.where(near >= 0, near-2*n, near+2*n)
            for flags in product((False, True), repeat=3):
                sep = np.where(np.array(flags)[:, None, None, None], alternate, near)
                projection = np.clip((sep*v).sum(axis=0), -3*n//4, 3*n//4)
                cost = ((3*sep-v*projection)**2).sum(axis=0)
                np.minimum(bond9, cost, out=bond9)
    return site_a, site_b, bond9


def choose_half(cost, groups):
    """Select low-cost whole symmetry orbits of exactly half the cell volume."""
    n = len(cost)
    flat = cost.ravel()
    ranked = sorted(((int(flat[g].sum()), len(g), i) for i, g in enumerate(groups)),
                    key=lambda row: (Fraction(row[0], row[1]), row[2]))
    target = n**3//2
    cut = int(np.searchsorted(np.cumsum([size for _, size, _ in ranked]), target))
    for width in (12, 32, len(ranked)):
        lo = max(0, cut-width)
        hi = min(len(ranked), cut+width+1)
        need = target-sum(size for _, size, _ in ranked[:lo])
        best = {0: (0, ())}
        for score, size, i in ranked[lo:hi]:
            for used, (value, selected) in list(best.items()):
                total = used+size
                if total <= need and (total not in best or value+score < best[total][0]):
                    best[total] = value+score, selected+(i,)
        if need in best:
            chosen = [i for _, _, i in ranked[:lo]]+list(best[need][1])
            break
    else:
        raise ValueError("No half-volume orbit selection")
    mask = np.zeros(n**3, bool)
    for i in chosen:
        mask[groups[i]] = True
    mask = mask.reshape((n,)*3)
    assert int(mask.sum())*2 == n**3
    assert np.array_equal(mask, mask.transpose(1, 2, 0))
    assert np.array_equal(mask, np.flip(mask, (0, 1)))
    return mask


def flux_trial(mask, high, scale=2**20):
    """Optimize a periodic RT0 flux, then balance and integrate using integers."""
    n = len(mask)
    r = np.where(mask == high, 1, 25)
    axes = (1, 2, 3)
    freq = np.indices((n, n, n//2+1))
    symbol = 1-np.exp(-2j*np.pi*freq/n)
    norm = (abs(symbol)**2).sum(axis=0)
    norm[0, 0, 0] = 1

    def project(field):
        modes = np.fft.rfftn(field, axes=axes)
        correction = (symbol*modes).sum(axis=0)/norm
        return np.fft.irfftn(modes-symbol.conj()*correction, s=mask.shape, axes=axes)

    def mass(flux):
        action = np.empty_like(flux)
        for i, face in enumerate(flux):
            previous = np.roll(face, 1, i)
            action[i] = (r*(2*face+previous)+np.roll(r*(face+2*previous), -1, i))/6
        return project(action)

    flux = np.zeros((3,)+mask.shape)
    residual = np.zeros_like(flux)
    residual[0] = 1
    direction = residual.copy()
    energy = float(n**3)
    for _ in range(180):
        action = mass(direction)
        step = energy/np.sum(action*direction)
        flux += step*direction
        residual -= step*action
        updated = np.sum(residual**2)
        if updated < 1e-18*n**3:
            break
        direction = residual+(updated/energy)*direction
        energy = updated
    assert np.isfinite(flux).all() and np.max(abs(flux))*scale < 2**32
    faces = np.rint(flux*scale).astype(np.int64)
    divergence = sum(face-np.roll(face, 1, i) for i, face in enumerate(faces))
    for i, face in enumerate(faces):
        current = np.moveaxis(face, i, 0)
        error = np.moveaxis(divergence, i, 0)
        current[:-1] -= np.cumsum(error[:-1], axis=0)
        error[-1] = error.sum(axis=0)
        error[:-1] = 0
    assert not np.any(sum(face-np.roll(face, 1, i) for i, face in enumerate(faces)))
    assert 9*int(np.max(abs(faces)))**2 < 2**63
    cost = np.zeros(mask.shape, dtype=np.int64)
    for i, face in enumerate(faces):
        previous = np.roll(face, 1, i)
        cost += face**2+face*previous+previous**2
    work = Fraction(sum(map(int, faces[0].flat)), scale*n**3)
    resistance = Fraction(sum(map(int, cost[r == 1]))+25*sum(map(int, cost[r == 25])),
                          3*scale**2*n**3)
    return work**2/resistance


def score_box(mask):
    lower = [flux_trial(mask, high) for high in (True, False)]
    upper = []
    for z in (Fraction(25), Fraction(1, 25)):
        low, high = trial_integrals(mask, z, False)
        upper.append((low+z*high)/max(1, z))
    assert all(a <= b for a, b in zip(lower, upper))
    return lower, upper


def main():
    n = 24
    a, b, bond = diamond_distances(n)
    groups = tetrahedral_orbits(n)
    # Tube costs are weighed against each site's cost. Equal weights give straight,
    # uniform-radius diamond bonds. Larger tube weights retain hub volume at thin necks.
    cutoff = Fraction(4321, 16250)-Fraction(34, 10**7)
    found = set()
    for weight_a, weight_b, weight_t in ((1, 1, 1), (1, 1, 2), (1, 1, 3),
                                        (1, 2, 5), (1, 4, 8), (1, 8, 12)):
        mask = choose_half(np.minimum(np.minimum(9*weight_a*a, 9*weight_b*b),
                                      weight_t*bond), groups)
        assert all(np.unique(mask.ravel()[g]).size == 1 for g in groups)
        key = np.packbits(mask).tobytes()
        assert key not in found
        found.add(key)
        lower, upper = score_box(mask)
        for reverse in (False, True):
            i, j = (1, 0) if reverse else (0, 1)
            lo = (841*lower[i]+10201*lower[j])/16900
            hi = (841*upper[i]+10201*upper[j])/16900
            assert lo <= hi < Fraction(25711361, 10**8) < cutoff
            def outward(value, up):
                num = value.numerator*10**8
                rounded = -((-num)//value.denominator) if up else num//value.denominator
                return f"{rounded/10**8:.8f}"
            print((weight_a, weight_b, weight_t), "reverse" if reverse else "direct",
                  outward(lo, False), outward(hi, True),
                  "below" if hi < cutoff else "crossing" if lo >= cutoff else "overlap",
                  flush=True)


if __name__ == "__main__":
    main()
