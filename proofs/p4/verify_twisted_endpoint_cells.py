"""Two-sided endpoint bounds for properly cubic cells with a handed distortion."""

from collections import deque
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

import numpy as np

from verify_endpoint_cell_trials import trial


def rotations():
    for perm in permutations(range(3)):
        parity = (-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        for signs in product((-1,1), repeat=3):
            if parity*prod(signs) == 1:
                yield perm, signs


def voxel_orbits(n):
    group = list(rotations())
    points = set(product(range(1-n,n,2), repeat=3))
    orbits = []
    while points:
        point = min(points)
        orbit = sorted({tuple(s*p for s,p in zip(signs,(point[i] for i in perm)))
                        for perm,signs in group})
        points.difference_update(orbit)
        x,y,z = point
        base = (x*x+y*y+z*z)*n**13
        twist = prod(t*(n*n-t*t) for t in point)*(x*x-y*y)*(y*y-z*z)*(z*z-x*x)
        pixels = [tuple((w+n-1)//2 for w in p) for p in orbit]
        orbits.append((base,twist,pixels))
    return orbits


def twisted_cell(n, orbits, amplitude):
    ranked = sorted((base+amplitude*twist, pixels) for base,twist,pixels in orbits)
    return half_volume_cell(n,ranked)


def half_volume_cell(n, ranked):
    """Fill sorted, symmetry-invariant voxel groups to exactly half the cell."""
    target = n**3//2
    counts = np.cumsum([len(pixels) for _,pixels in ranked])
    cutoff = int(np.searchsorted(counts, target))
    for width in (8,16,32,len(ranked)):
        lo,hi = max(0,cutoff-width),min(len(ranked),cutoff+width+1)
        remaining = target-(int(counts[lo-1]) if lo else 0)
        choices = {0: (0,())}
        for i in range(lo,hi):
            score,pixels = ranked[i]
            size = len(pixels)
            for count,(cost,used) in tuple(choices.items()):
                new = count+size
                value = cost+size*score
                if new<=remaining and (new not in choices or value<choices[new][0]):
                    choices[new] = value,used+(i,)
        if remaining in choices:
            indices = list(range(lo))+list(choices[remaining][1])
            break
    else:
        raise ValueError("No half-volume union of rotation orbits.")
    mask = np.zeros((n,n,n), dtype=bool)
    for i in indices:
        mask[tuple(zip(*ranked[i][1]))] = True
    assert 2*mask.sum() == mask.size
    for perm,signs in rotations():
        transformed = mask.transpose(perm)
        for i,sign in enumerate(signs):
            if sign<0:
                transformed = np.flip(transformed,i)
        assert np.array_equal(transformed, mask)
    return mask


def winding_dimensions(mask):
    """Lift face-neighbor paths to the cover and compute the period spans."""
    n = mask.shape[0]
    unseen = set(map(tuple,np.argwhere(mask).tolist()))
    components = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        lift = {start:start}
        queue = deque([start])
        basis = []
        while queue:
            vertex = queue.popleft()
            for i,sign in product(range(3),(-1,1)):
                new_lift = list(lift[vertex])
                new_lift[i] += sign
                next_vertex = tuple(t%n for t in new_lift)
                if next_vertex in unseen:
                    unseen.remove(next_vertex)
                    lift[next_vertex] = tuple(new_lift)
                    queue.append(next_vertex)
                elif next_vertex in lift and len(basis)<3:
                    diff = tuple(t-s for t,s in zip(new_lift,lift[next_vertex]))
                    if not any(diff):
                        continue
                    if not basis:
                        basis.append(diff)
                    elif len(basis)==1 and any(np.cross(basis[0],diff)):
                        basis.append(diff)
                    elif len(basis)==2 and np.dot(np.cross(*basis),diff):
                        basis.append(diff)
        components.append((len(lift),len(basis)))
    return sorted(components,reverse=True)


def main(n, amplitudes):
    if n<=0 or n%2:
        raise ValueError("A positive even side length is needed for exact half volume.")
    orbits = voxel_orbits(n)
    reference_upper = {50:2439450, 125:2431097, 250:2412795, 500:2377694, 1000:2289546}
    for amplitude in amplitudes:
        mask = twisted_cell(n,orbits,amplitude)
        bounds = [trial(phase) for phase in [mask,~mask]]
        (h,h_upper),(l,l_upper) = bounds
        assert h<=h_upper and l<=l_upper
        score = (h+16*l)/25,(h_upper+16*l_upper)/25
        def interval(pair):
            lower,upper = pair
            scale = 10**7
            return (lower.numerator*scale//lower.denominator/scale,
                    -((-upper.numerator*scale)//upper.denominator)/scale)
        topology = [winding_dimensions(phase) for phase in [mask,~mask]]
        if n==24 and amplitude in reference_upper:
            assert score[1] <= Q(reference_upper[amplitude],10**7)
            rank_high = 3 if amplitude<=250 else 0
            assert topology == [[(n**3//2,rank_high)],[(n**3//2,3)]]
            if amplitude==250:
                assert h>=Q(905646,10**7) and h_upper<=Q(1125390,10**7)
                assert l_upper<=Q(3699655,10**7)
        print(f"{n}^3 amplitude {amplitude}: H {interval(bounds[0])}, L {interval(bounds[1])}, "
              f"score {interval(score)}, winding {topology}",flush=True)
        if score[0]>=Q(77,300)-Q(116,10**7):
            print("Crossed the certified unrestricted threshold.",flush=True)


if __name__ == "__main__":
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 24,
         [int(value) for value in sys.argv[2:]] or [50,125,250,500,1000])
