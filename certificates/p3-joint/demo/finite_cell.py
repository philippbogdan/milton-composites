"""Finite periodic witness for the two-fifths example, with its exact error budget.

    python3 demo/finite_cell.py demo/certificates/natural_2_5_10.json

The certificate's upper witness is a ball assemblage that fills the cube in measure.  This script truncates it:

  * the period cube consists of BLOCK^3 congruent cubes with centred indices -HALF..HALF on each axis;
  * each cube carries the same packing: one inscribed ball, then SUBDIVISIONS^3 subcubes, of which those disjoint
    from the ball interior are retained and receive the same rule, through GENERATIONS generations;
  * every ball has the four layers (1, z, 1, z) of the certificate, so its phase-1 share is exactly f;
  * the uncovered part of cube (i, j, k) is phase 1 exactly when the sorted absolute indices are in VOID_CLASSES.

The classes are unions of orbits of the signed coordinate permutations, so the cell is cubic, and they contain
exactly f*BLOCK^3 cubes, so the fraction is exactly f.  With the exact ball field inside every ball and a uniform
field outside (and the exact ball current divided by s inside, uniform outside), at every contrast
    s_fin <= (1 - rho) s + rho a_bar,        1/s_fin <= (1 - rho)/s + rho r_bar,
where s is the ball reading, rho the uncovered volume fraction, a_bar = 1 + f(z-1) and r_bar = 1 - f + f/z.
The uncovered fraction satisfies rho <= 48/SUBDIVISIONS + 2^-GENERATIONS.  Standard library only.
"""
import argparse
import json
import random
import sys
from fractions import Fraction as Fr
from itertools import permutations, product
from math import floor, isqrt

if __package__:
    from .verify_certificate import verify_data
else:
    from verify_certificate import verify_data

BLOCK, HALF = 5, 2
SUBDIVISIONS, GENERATIONS = 2**27, 22
VOID_CLASSES = {(0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 1, 2)}


def phase_in_packing(local, background, layer_ends):
    """Follow the child cubes. Local coordinates are in [0,1), and layer ends are volume shares."""
    for _ in range(GENERATIONS):
        radius_squared = sum((2 * x - 1)**2 for x in local)
        if radius_squared <= 1:
            sixth = radius_squared**3
            for index, end in enumerate(layer_ends):
                if sixth <= end**2:
                    return index % 2
            return 1
        scaled = [SUBDIVISIONS * x for x in local]
        child = [floor(x) for x in scaled]
        # Twice the center-to-child distance on each axis, measured in child sides.
        nearest = [max(0, 2 * i - SUBDIVISIONS, SUBDIVISIONS - 2 * (i + 1)) for i in child]
        if sum(g**2 for g in nearest) < SUBDIVISIONS**2:
            return background
        local = [x - i for x, i in zip(scaled, child)]
    return background


def make_phase(volumes):
    """Return the indicator of the finite cell for any rational spatial point."""
    volumes = tuple(map(Fr, volumes))
    if len(volumes) != 4 or min(volumes) < 0 or sum(volumes) != 1 or volumes[1] + volumes[3] != Fr(2, 5):
        raise ValueError("this void colouring requires four nonnegative shares with phase-z fraction 2/5")
    layer_ends = (volumes[0], sum(volumes[:2]), sum(volumes[:3]))

    def phase(point):
        if len(point) != 3:
            raise ValueError("a spatial point needs three coordinates")
        shifted = [BLOCK * (Fr(x) % 1) + Fr(1, 2) for x in point]
        index = [floor(x) for x in shifted]
        local = [x - i for x, i in zip(shifted, index)]
        centred = sorted(abs((i + HALF) % BLOCK - HALF) for i in index)
        background = int(tuple(centred) in VOID_CLASSES)
        return phase_in_packing(local, background, layer_ends)

    return phase


def main(path, point=None):
    with open(path) as stream:
        cert = json.load(stream)
    verify_data(cert, output=lambda *args: None)
    f = Fr(cert["problem"]["fraction"])
    zs = [Fr(v) for v in cert["problem"]["contrasts"]]
    ys = [Fr(v) for v in cert["problem"]["readings"]]
    L = Fr(cert["bracket"]["L"])
    volumes = [Fr(v) for v in cert["upper_witness"]["volumes"]]
    ball = [Fr(v) for v in cert["upper_witness"]["readings"]]
    phase = make_phase(volumes)

    # exact fraction and cubic symmetry of the void colouring
    cubes = list(product(range(-HALF, HALF + 1), repeat=3))
    coloured = [c for c in cubes if tuple(sorted(map(abs, c))) in VOID_CLASSES]
    assert Fr(len(coloured), len(cubes)) == f, "the void classes do not have share f"
    for perm in permutations(range(3)):
        for signs in product((1, -1), repeat=3):
            image = {tuple(s * c[p] for s, p in zip(signs, perm)) for c in coloured}
            assert image == set(coloured)
    print("void colouring: %d of %d cubes, share %s = f, invariant under the 48 signed permutations"
          % (len(coloured), len(cubes), f))

    # exact error budget
    rho = Fr(48, SUBDIVISIONS) + Fr(1, 2**GENERATIONS)
    worst = Fr(0)
    for z, y, s in zip(zs, ys, ball):
        up = 1 + f * (z - 1) - s                       # a_bar - s
        down = s * (s * (1 - f + f / z) - 1)           # s (s r_bar - 1)
        assert up >= 0 and down >= 0
        error = abs(s - y) + rho * max(up, down)
        worst = max(worst, error)
        print(f"At contrast {z}, the finite-cell error is at most {error}.")
    print(f"Uncovered fraction at most {rho}")
    print(f"Finite-cell upper bound {worst}")
    print(f"Gap from the certified lower bound {worst - L}")
    if not 0 <= worst - L < Fr(cert["problem"]["tolerance"]):
        raise ValueError("the finite packing does not meet the requested gap")
    if point is not None:
        print(f"Phase at {tuple(point)} is {phase(point)}.")

    # sample checks of the phase function
    bounds = [Fr(0), volumes[0], volumes[0] + volumes[1], volumes[0] + volumes[1] + volumes[2], Fr(1)]
    ray = []
    expected_ray = []
    for layer, (lo, hi) in enumerate(zip(bounds, bounds[1:])):
        if lo == hi:
            continue
        r0, r1 = Fr(0), Fr(1)
        while True:
            r = (r0 + r1) / 2
            if lo < r**3 < hi:
                break
            if r**3 <= lo:
                r0 = r
            else:
                r1 = r
        ray.append(phase((r / (2 * BLOCK), 0, 0)))
        expected_ray.append(layer % 2)
    assert ray == expected_ray
    # A child straddling the parent ball along its body diagonal.
    i0 = (SUBDIVISIONS + isqrt((SUBDIVISIONS**2 - 1) // 3)) // 2
    local = (i0 + Fr(999, 1000)) / SUBDIVISIONS
    assert 3 * (2 * i0 - SUBDIVISIONS) ** 2 < SUBDIVISIONS ** 2 and 3 * (2 * local - 1) ** 2 > 1
    for cube in ((0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 0, 0), (2, 2, 0), (2, 1, 1), (2, 2, 1), (-2, 2, -2)):
        expected = int(tuple(sorted(map(abs, cube))) in VOID_CLASSES)
        assert phase([(c + local - Fr(1, 2)) / BLOCK for c in cube]) == expected, cube
    rng = random.Random(5)
    points = [[Fr(rng.randrange(10**9), 10**9) for _ in range(3)] for _ in range(4000)]
    share = Fr(sum(phase(p) for p in points), len(points))
    for p in points[:600]:
        perm = rng.sample(range(3), 3)
        image = [rng.choice((1, -1)) * p[k] for k in perm]
        assert phase(image) == phase(p)
    print("phase function: layers along a ray %s, void colouring in ten cubes, sampled phase-1 share %.4f (f = %.4f), "
          "symmetric on 600 samples" % (ray, share, f))
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    parser.add_argument("--point", nargs=3, metavar=("X", "Y", "Z"))
    args = parser.parse_args()
    try:
        sys.exit(main(args.certificate, args.point))
    except (ValueError, KeyError, IndexError, ZeroDivisionError, OSError) as error:
        parser.exit(1, f"Finite-cell verification failed. {error}\n")
