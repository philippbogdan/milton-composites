# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint>=0.7"]
# ///
"""Exclude cavity-free balls at two symmetry points using exterior data alone."""
from functools import lru_cache
from itertools import product

import numpy as np
from flint import arb, ctx

from certify_physical_obstacle import DATA, SCALE, rational


ctx.prec = 160
ONE = arb(1)
ROOT2 = arb(2).sqrt()
RHO = 1 - (778 + 285 * arb(17).sqrt()) / (4 * 832)
KAPPA = (1 - RHO) / 3
STEP = rational("0.006")
AXES = ((1, 0, 0), (1, 1, 0), (1, 1, 1))

# Offsets are thousandths of a period, coefficients are billionths.
# Only these rounded witnesses enter the proof.
WITNESSES = (
    ((1, 1, 0), "0.488491617", "0.070",
     [(0, -370439568), (1, 461485924), (7, -115510820), (18, 34902276),
      (27, -13027549), (38, 3332568), (44, -1150160), (50, 146616), (57, -4520)]),
    ((1, 1, 1), "0.522104", "0.106",
     [(0, -348630471), (2, 470326627), (10, -144785785), (27, 28354460),
      (44, -6387629), (65, 1118088), (74, -368793), (84, 28148)]),
)


def basis(s, size):
    y = 2 * s - 1
    values = [ONE, y]
    for _ in range(2, size):
        values.append(2 * y * values[-1] - values[-2])
    return np.array(values[:size], dtype=object)


def chebyshev(coefficients, *coordinates):
    values = coefficients
    for coordinate in reversed(coordinates):
        values = values @ basis(coordinate, values.shape[-1])
    return values / SCALE


def support_radii(graph):
    # The physical comparison proves the same 6.93e-8 radial error everywhere.
    error = rational("6.93e-8")
    return {direction: arb(sum(direction)).sqrt() * chebyshev(graph, *direction[1:])
            + arb(0, error) for direction in AXES}


def physical_barrier(graph, field, direction, x, displacement, upper):
    a = x / arb(sum(direction)).sqrt()
    # The displacement follows (1,-1,0)/sqrt(2). Reflect and sort into the
    # symmetry chamber. Permuting the last two coordinates preserves the data.
    X = a + displacement / ROOT2
    if direction[-1]:
        Y, Z = a, a - displacement / ROOT2
    else:
        Y, Z = a - displacement / ROOT2, arb(0)
    assert Z >= 0 and X < ONE / 2
    delta = rational("7.4e-8") * (-1 if upper else 1)
    epsilon = arb(21) / 2**30
    scale = 1 + delta
    X = (X + rational("0.118") * delta) / scale
    v, w = (Y / (scale * X))**2, (Z / (scale * X))**2
    surface = chebyshev(graph, v, w)
    t = (X - surface) / (ONE / 2 - surface)
    if t < 0:
        return arb(0)
    assert t >= 0
    denom = 1 + epsilon if upper else 1 - epsilon
    return scale**2 / denom * t**2 * chebyshev(field, t, v, w)


def field_interval(graph, field, direction, x):
    off_lo, off_hi = (physical_barrier(graph, field, direction, x, STEP, upper)
                      for upper in (False, True))
    ax_lo, ax_hi = (physical_barrier(graph, field, direction, x, 0, upper)
                    for upper in (False, True))
    return (KAPPA + 2 * RHO * (off_lo - ax_hi) / STEP**2,
            KAPPA + 2 * RHO * (off_hi - ax_lo) / STEP**2)


def positive_kernel_integral(terms, divisions=14):
    """Upper-bound the positive part of a signed sum of axial Poisson kernels."""
    size = 2**divisions
    curvature = sum(15 * abs(weight) * t**2 * (1 - t**2) / (1 - t)**7
                    for _, t, weight in terms)

    @lru_cache(maxsize=None)
    def values(index):
        mu = 2 * arb(index) / size - 1
        kernels, primitive = [], arb(0)
        for positive_t, t, weight in terms:
            den = 1 - 2 * t * mu + t**2
            factor = weight * (1 - t**2) / den.sqrt()
            kernels.append(factor / den)
            primitive += factor / t if positive_t else weight * mu
        return kernels, primitive

    def integrate(left, right):
        lk, lp = values(left)
        rk, rp = values(right)
        lower, upper = arb(0), arb(0)
        for (_, _, weight), a, b in zip(terms, lk, rk):
            if weight > 0:
                lower += a
                upper += b
            else:
                lower += b
                upper += a
        if upper <= 0:
            return arb(0)
        if lower >= 0:
            return (rp - lp) / 2
        if right == left + 1:
            lv, rv = sum(lk), sum(rk)
            trapezoid = (lv + abs(lv) + rv + abs(rv)) / 4
            return (trapezoid + curvature / (2 * size**2)) / size
        mid = (left + right) // 2
        return integrate(left, mid) + integrate(mid, right)

    return integrate(0, size)


def cavity_test(graph, field, radii, direction, location, excluded, witness):
    center, d = rational(location), rational(excluded)
    # A more accurate independent bracket is available at the face diagonal.
    if direction == (1, 1, 0):
        support = arb("0.4884915855 +/- 0.0000000305")
    else:
        support = radii[direction]
    assert center > support and center - support < rational("0.000001")
    assert center / arb(sum(direction)).sqrt() + d < ONE / 2
    terms, measured = [], arb(0)
    for offset, integer in witness:
        s, weight = arb(offset) / 1000, arb(integer) / 10**9
        t = s / (d - STEP)
        assert t >= 0 and t < 1
        lo, hi = field_interval(graph, field, direction, center + s)
        assert lo <= hi
        measured += weight * (lo if integer > 0 else hi)
        terms.append((offset > 0, t, weight))
    bound = positive_kernel_integral(terms)
    gap = measured - bound
    print(direction, "cavity-free radius excluded", excluded,
          "measured lower", float(measured.lower()), "Poisson upper", float(bound.upper()),
          "gap", float(gap.lower()), flush=True)
    assert gap > rational("1e-6")


def unit_dot(a, b):
    return arb(sum(i*j for i, j in zip(a, b))) / arb(sum(a) * sum(b)).sqrt()


def exclude_labels(radii, direction, family, cutoff):
    """Apply the two supporting-plane inequalities to every label magnitude."""
    R = radii[direction]
    N = 4096
    end = radii[family].upper()
    cosine = unit_dot(direction, family)
    angles = [unit_dot(other, family) for other in AXES]
    smallest = ONE
    for j in range(N):
        length = end * (arb(2*j + 1) + arb(0, 1)) / (2*N)
        # The signed permutation closest to the tested outer point minimizes a.
        a = (R**2 + length**2 - 2 * R * length * cosine).sqrt()
        assert a > 0
        dist = min((radii[other] - length * co).upper()
                   for other, co in zip(AXES, angles))
        if dist < 0:
            continue
        bound = ((1 + KAPPA) * a - (1 - KAPPA) * dist**2 / a) / 2
        smallest = min(smallest, bound.lower())
    print(direction, "label family", family, "required distance >", float(smallest), flush=True)
    assert smallest > rational(cutoff)


def main():
    data = np.load(DATA, allow_pickle=False)
    graph, field = data["g"].astype(object), data["P"].astype(object)
    radii = support_radii(graph)
    for entry in WITNESSES:
        cavity_test(graph, field, radii, *entry)
    for direction, family in product(AXES[1:], AXES):
        if family != direction:
            cutoff = "0.105" if direction == AXES[1] else "0.149"
            exclude_labels(radii, direction, family, cutoff)
    # Distinct directions of the same family have scalar product at most
    # 1/2 (face diagonals) or 1/3 (body diagonals). The axial supporting
    # planes bound the inradius of O about any label by R_100.
    for direction, cosine, cutoff in [(AXES[1], ONE / 2, "0.098"),
                                      (AXES[2], ONE / 3, "0.160")]:
        a = radii[direction] * (1 - cosine**2).sqrt()
        bound = ((1 + KAPPA) * a - (1 - KAPPA) * radii[AXES[0]]**2 / a) / 2
        print(direction, "nonmatching direction of the same family >", float(bound.lower()), flush=True)
        assert bound > rational(cutoff)


if __name__ == "__main__":
    main()
