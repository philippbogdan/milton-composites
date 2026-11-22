"""Certify both endpoints of half-volume periodic cubic cells built around linked rings."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product

import numpy as np

from verify_endpoint_cell_trials import trial
from verify_twisted_endpoint_cells import half_volume_cell, winding_dimensions


def ring_cell(n, radius, offset):
    """Integer coordinates measure 1/(2n) periods; each ring normal is a coordinate axis."""
    groups = defaultdict(list)
    for pixel in product(range(n),repeat=3):
        key = tuple(sorted(abs(2*i+1-n) for i in pixel))
        groups[key].append(pixel)

    def ring_score(point, normal, shift_axis, shift):
        u = list(point)
        u[shift_axis] = (u[shift_axis]-shift+n)%(2*n)-n
        radial = sum(v*v for v in u)-radius**2
        return radial**2+4*radius**2*u[normal]**2

    ranked = []
    for key, pixels in groups.items():
        cost = min(ring_score(key,i,j,shift)
                   for i,j in permutations(range(3),2) for shift in (-offset,offset))
        ranked.append((cost,pixels))
    mask = half_volume_cell(n,sorted(ranked))
    assert all(np.array_equal(mask,mask.transpose(p)) for p in permutations(range(3)))
    assert all(np.array_equal(mask,np.flip(mask,i)) for i in range(3))
    return mask


def rounded_interval(lower, upper):
    scale = 10**7
    lo = lower.numerator*scale//lower.denominator
    hi = -((-upper.numerator*scale)//upper.denominator)
    return f"[{lo/scale:.7f}, {hi/scale:.7f}]"


def score(first, second):
    return tuple((h+16*l)/25 for h,l in zip(first,second))


def evaluate(n, radius, offset):
    cell = ring_cell(n,radius,offset)
    endpoints = [trial(phase) for phase in (cell,~cell)]
    (h,h_upper),(l,l_upper) = endpoints
    direct,reverse = score(*endpoints),score(*reversed(endpoints))
    topology = [winding_dimensions(phase) for phase in (cell,~cell)]
    print(f"{n}^3 R={radius}/{2*n}, offset={offset}/{2*n}, "
          f"H {rounded_interval(h,h_upper)}, L {rounded_interval(l,l_upper)}, "
          f"scores {rounded_interval(*direct)}, {rounded_interval(*reverse)}, "
          f"components {topology}",flush=True)
    if max(direct[0],reverse[0])>=Q(77,300)-Q(116,10**7):
        print("Crossed the certified unrestricted threshold.",flush=True)


def sweep(n, first_radius, last_radius):
    threshold = Q(77,300)-Q(116,10**7)
    largest = [(-1,None),(-1,None)]
    count = refined = 0
    for radius in range(first_radius,last_radius+1):
        for offset in range(1,radius):
            cell = ring_cell(n,radius,offset)
            ring, matrix = trial(cell),trial(~cell)
            if max(score(ring,matrix)[1],score(matrix,ring)[1])>=threshold:
                # Subdivision gives additional admissible trials on the identical cell.
                fine = cell.repeat(2,axis=0).repeat(2,axis=1).repeat(2,axis=2)
                fine_ring, fine_matrix = trial(fine), trial(~fine)
                ring = max(ring[0],fine_ring[0]), min(ring[1],fine_ring[1])
                matrix = max(matrix[0],fine_matrix[0]), min(matrix[1],fine_matrix[1])
                assert ring[0]<=ring[1] and matrix[0]<=matrix[1]
                refined += 1
                print(f"Refined {radius} {offset}, scores "
                      f"{rounded_interval(*score(ring,matrix))}, "
                      f"{rounded_interval(*score(matrix,ring))}.",flush=True)
            for label,first,second in (("rings",ring,matrix),("matrix",matrix,ring)):
                pair = score(first,second)
                for j in (0,1):
                    if pair[j]>largest[j][0]:
                        largest[j] = pair[j],(radius,offset,label)
                if pair[1]>=threshold:
                    print(f"Remaining candidate {radius} {offset} {label} "
                          f"{rounded_interval(*pair)}",flush=True)
                count += 1
    print(f"{count} labeled cells at side {n}, radii {first_radius} through {last_radius}, "
          f"{refined} masks refined.")
    for kind,(reading,parameters) in zip(("lower","upper"),largest):
        print(f"Largest {kind} reading {rounded_interval(reading,reading)} at {parameters}.")
    if n==24:
        assert largest[1][0] < Q(2559074,10**7)
        if first_radius<=23<=last_radius:
            assert largest[1][1] == (23,12,"matrix")
            assert largest[1][0] > Q(2559073,10**7)
    return largest


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv)>1 else 24
    if len(sys.argv)>2 and sys.argv[2]=="--sweep":
        lo,hi = (map(int,sys.argv[3:]) if len(sys.argv)>3 else (2,n-1))
        if n%4 or not 2<=lo<=hi<n:
            raise ValueError("Use a side divisible by four and 2 <= lo <= hi < n.")
        sweep(n,lo,hi)
        sys.exit(0)
    cases = ([(int(r),int(d)) for r,d in (v.split(",") for v in sys.argv[2:])]
             if len(sys.argv)>2 else [(15,6),(17,9),(20,7),(20,13),(23,8),(23,14)])
    for radius,offset in cases:
        if not 0<offset<radius<n or n%4:
            raise ValueError("Use a side divisible by four and 0 < offset < radius < n.")
        evaluate(n,radius,offset)
