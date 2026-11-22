"""Reproduce the three-reading minimax certificate with exact SymPy arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import floor

import sympy as sp

from demo.finite_cell import GENERATIONS, SUBDIVISIONS, phase_in_packing


Q = sp.Rational
Z = sp.Symbol("z", positive=True)
NODES = (2, 3, 4)
FRACTION = Q(1, 2)
DELTA = Q(1, 200_000)
READINGS = (Q(120800419, 83800000), Q(362399, 200000), Q(30400071, 14200000))
LAYER_VOLUMES = (Q(1, 20), Q(1, 4), Q(9, 20), Q(1, 4))


def coat(shell, core, core_share):
    """Dipole conductivity of a concentric coated ball in three dimensions."""
    return sp.cancel(shell + 3 * shell * core_share * (core - shell)
                     / (3 * shell + (1 - core_share) * (core - shell)))


def single_pole(z, pole):
    h = z - 1
    return 1 + h / sp.Integer(2) - h**2 / (12 * (1 + pole * h))


def bounds(z):
    return single_pole(z, Q(1, 6)), single_pole(z, Q(5, 6))


def transform(z, s):
    """P = B/a2 from the archived concavity inequality (21), for z > 1."""
    lo, hi = bounds(z)
    return sp.cancel((z + 5) * (2 * z + 1) * (s - lo)
                     / (3 * (5 * z + 1) * (hi - s)))


def xi(z):
    return (2 * (z + 1 / sp.sympify(z)) + 5) / 9


def ball_response(contrast, volumes):
    assert min(volumes) >= 0 and volumes[1] + volumes[3] == FRACTION
    response, filled = 1, volumes[0]
    for shell, volume in zip((contrast, 1, contrast), volumes[1:]):
        response = coat(shell, response, filled / (filled + volume))
        filled += volume
    assert filled == 1
    return response


def check_minimax(response):
    law = 2 * Z * (Z**3 + 21 * Z**2 + 27 * Z + 5) / (11 * Z**3 + 69 * Z**2 + 27 * Z + 1)
    assert sp.cancel(response - law) == 0
    values = tuple(response.subs(Z, z) for z in NODES)
    errors = tuple(y - s for y, s in zip(READINGS, values))
    assert errors == (DELTA, -DELTA, DELTA)
    assert sp.cancel(transform(Z, response) - (1 + xi(Z)) / 2) == 0

    # For smaller error the two end values exceed the indicated face values
    # and the central value is below its face value. P is strictly increasing
    # in conductivity in each of these three boxes.
    for z, y in zip(NODES, READINGS):
        lo, hi = bounds(z)
        assert lo < y - DELTA <= y + DELTA < hi
    x1, x2, x3 = map(xi, NODES)
    left = (x3 - x2) / (x3 - x1)
    assert left == Q(11, 21)
    end1 = transform(NODES[0], READINGS[0] - DELTA)
    middle = transform(NODES[1], READINGS[1] + DELTA)
    end3 = transform(NODES[2], READINGS[2] - DELTA)
    assert left * end1 + (1 - left) * end3 == middle
    print("Coated-ball readings", values)
    print("Target readings", READINGS)
    print("Signed errors (target minus geometry)", errors)
    print("Concavity bound at the box faces", middle)
    print("Certified optimal error interval", (DELTA, DELTA))


def check_elementary_tests():
    z_with_one = (1,) + NODES
    s_with_one = (Q(1),) + READINGS
    slopes = tuple((s1 - s0) / (x1 - x0) for x0, x1, s0, s1 in
                   zip(z_with_one, z_with_one[1:], s_with_one, s_with_one[1:]))
    assert FRACTION > slopes[0] > slopes[1] > slopes[2] > 0
    resistivities = sorted((Q(1, z), 1 / s) for z, s in zip(z_with_one, s_with_one))
    reciprocal_slopes = [(s1 - s0) / (x1 - x0) for (x0, s0), (x1, s1)
                         in zip(resistivities, resistivities[1:])]
    assert reciprocal_slopes[0] > reciprocal_slopes[1] > reciprocal_slopes[2] >= FRACTION
    linear_slack = 8032 - 9317 * READINGS[0] + 4096 * READINGS[1] - 945 * READINGS[2]
    assert linear_slack > 0  # The archived sharp three-reading inequality (19).
    print("Secant slopes starting at z=1", slopes)
    print("Slack in inequality (19)", linear_slack)


def finite_phase(point):
    """Evaluate the finite periodic upper witness at three rational coordinates.

    Return 1 for conductivity z and 0 for conductivity 1. Cubes are half-open
    and spherical interfaces belong to the inner layer.
    """
    if len(point) != 3:
        raise ValueError("A point must have three coordinates.")
    shifted = [2 * (Fraction(x) % 1) + Fraction(1, 2) for x in point]
    indices = [floor(x) for x in shifted]
    background = sum(indices) % 2
    local = [x - i for x, i in zip(shifted, indices)]
    return phase_in_packing(local, background, (Fraction(1, 20), Fraction(3, 10), Fraction(3, 4)))


def check_finite_cell(response):
    uncovered_bound = Q(48, SUBDIVISIONS) + Q(1, 2**GENERATIONS)
    for z in NODES:
        s = response.subs(Z, z)
        mean_a = (1 + z) / sp.Integer(2)
        mean_resistivity = (1 + Q(1, z)) / 2
        assert 0 <= mean_a - s < 1
        assert 0 <= s * (s * mean_resistivity - 1) < 1
    assert uncovered_bound == Q(5, 8388608) < Q(1, 10**6)
    assert [finite_phase((x, 0, 0)) for x in (0, "1/8", "3/16", "15/64")] == [0, 1, 0, 1]
    assert finite_phase(("1/4", "1/4", "1/4")) == 1
    assert finite_phase(("3/4", "1/4", "1/4")) == 0
    print("Finite-cell error interval", (DELTA, DELTA + uncovered_bound))


def check_pair_attainability():
    q = 1 - FRACTION
    for i, j in combinations(range(len(NODES)), 2):
        first = transform(NODES[i], READINGS[i])
        last = transform(NODES[j], READINGS[j])
        b = (last - first) / (xi(NODES[j]) - xi(NODES[i]))
        a = first - b * xi(NODES[i])
        assert a > 0 and b > 0
        denom = (1 + b)**2 + a * FRACTION
        volumes = (a * FRACTION * q / denom, FRACTION * q / (q + b),
                   (1 + b)**2 * q / denom, b * FRACTION / (q + b))
        for k in (i, j):
            assert ball_response(NODES[k], volumes) == READINGS[k]
        print(f"Physical pair ({NODES[i]}, {NODES[j]}) verified")


def check_spectral_interpolant():
    # The common rational interpolant satisfies the normalized spectral tests
    # and Milton's real reciprocal inequality on the entire positive axis.
    atoms = (Q(1, 8), Q(1, 6), Q(4, 5), Q(5, 6))
    hs = [z - 1 for z in NODES]
    matrix = sp.Matrix([[1] * len(atoms)] + [[1 / (1 + h * t) for t in atoms] for h in hs])
    observations = sp.Matrix([Q(1, 12)] + [(1 + FRACTION * h - y) / h**2
                                             for h, y in zip(hs, READINGS)])
    weights = matrix.inv() * observations
    assert all(w > 0 for w in weights)
    curve = sp.cancel(1 + FRACTION * (Z - 1) - (Z - 1)**2
                      * sum(w / (1 + (Z - 1) * t) for w, t in zip(weights, atoms)))
    assert tuple(curve.subs(Z, z) for z in NODES) == READINGS
    assert sum(weights) == Q(1, 12)
    assert curve.subs(Z, 0) > 0 and FRACTION - sum(w / t for w, t in zip(weights, atoms)) > 0
    swapped = curve.subs(Z, 1 / Z)
    defect = sp.cancel(curve * swapped + (curve + Z * swapped) / (1 + Z) - 2)
    assert sp.cancel(defect.subs(Z, 1 / Z) - defect) == 0
    # On z >= 1 substitute z=1+h. A numerator with nonnegative
    # coefficients and a denominator with positive constant suffice.
    h = sp.Symbol("h")
    numerator, denominator = sp.fraction(sp.cancel(defect.subs(Z, 1 + h)))
    assert all(c >= 0 for c in sp.Poly(numerator, h).all_coeffs())
    assert denominator.subs(h, 0) > 0 and all(c >= 0 for c in sp.Poly(denominator, h).all_coeffs())
    print("Positive spectral weights", tuple(weights))
    print("The interpolant passes the real reciprocal inequality for every z > 0.")


def main():
    response = ball_response(Z, LAYER_VOLUMES)
    check_minimax(response)
    check_finite_cell(response)
    check_elementary_tests()
    check_pair_attainability()
    check_spectral_interpolant()


if __name__ == "__main__":
    main()
