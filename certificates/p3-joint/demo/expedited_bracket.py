"""Certify a three-reading fit using concavity of the transformed conductivity.

For an interior first contact with a nonnegative affine line, rational
bisection and four-layer coated balls certify any requested positive gap.
The lower inequality and all witness readings are recorded in the output.
See SOLUTION.md, equations (11) and (12), for the scope and proof.
"""
import argparse
import json
from fractions import Fraction as Fr
from math import ceil

from cond3d import affine_ball_volumes, frac, hs_pair, multicoated, p_inverse, p_transform, xi


class NotEligible(Exception):
    pass


def phi(f, zs, ys, L):
    (z1, z2, z3), (y1, y2, y3) = zs, ys
    x1, x2, x3 = xi(z1), xi(z2), xi(z3)
    lam = (x3 - x2) / (x3 - x1)
    return (lam * p_transform(f, z1, y1 - L) + (1 - lam) * p_transform(f, z3, y3 - L)
            - p_transform(f, z2, y2 + L))


def face_line(f, zs, ys, level):
    """Intercept and slope of the line through the two outer faces at the given error level."""
    x1, x3 = xi(zs[0]), xi(zs[2])
    pa, pc = p_transform(f, zs[0], ys[0] - level), p_transform(f, zs[2], ys[2] - level)
    b = (pc - pa) / (x3 - x1)
    return pa - b * x1, b


def ball(f, zs, ys, a, b):
    """Volumes, readings and exact largest error of the four-layer ball with P = a + b*xi."""
    volumes = affine_ball_volumes(f, a, b)
    readings = tuple(multicoated(z, (0, 1, 0, 1), volumes) for z in zs)
    assert all(r == p_inverse(f, z, a + b * xi(z)) for r, z in zip(readings, zs))
    assert volumes[1] + volumes[3] == f and sum(volumes) == 1 and min(volumes) >= 0
    return volumes, readings, max(abs(r - y) for r, y in zip(readings, ys))


def attempt(f, zs, ys, tol, step, limit):
    """Bracket the contact, then test a nearby line by its actual ball error."""
    lo, hi = 0, ceil(limit / step)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if phi(f, zs, ys, mid * step) >= 0:
            lo = mid
        else:
            hi = mid
    lower = lo * step
    top = lower if phi(f, zs, ys, lower) == 0 else min(hi * step, limit)
    a, b = face_line(f, zs, ys, top)
    a, b = max(Fr(0), a), max(Fr(0), b)
    # Short fractions make the geometry easier to reuse. Also try the exact line.
    candidates = [(a.limit_denominator(n), b.limit_denominator(n)) for n in (10, 100, 1000)]
    for intercept, slope in [*candidates, (a, b)]:
        volumes, readings, upper = ball(f, zs, ys, intercept, slope)
        if 0 <= upper - lower < tol:
            return lower, (intercept, slope, volumes, readings, upper)

    # Each outer face decreases with radius. These two comparisons bound
    # the signs of both line coefficients at the root anywhere in [lower,top].
    z1, _, z3 = zs
    y1, _, y3 = ys
    first_hi = p_transform(f, z1, y1 - lower)
    first_lo = p_transform(f, z1, y1 - top)
    last_hi = p_transform(f, z3, y3 - lower)
    last_lo = p_transform(f, z3, y3 - top)
    if last_hi < first_lo or xi(z3) * first_hi < xi(z1) * last_lo:
        raise NotEligible("the line at first contact has a negative coefficient")
    return None


def bracket(f, zs, ys, tol):
    f, tol = frac(f), frac(tol)
    zs = tuple(frac(z) for z in zs)
    ys = tuple(frac(y) for y in ys)
    if len(zs) != 3 or len(ys) != 3:
        raise NotEligible("provide exactly three contrasts and three readings")
    if not (0 < f < 1 and 1 < zs[0] < zs[1] < zs[2] and tol > 0):
        raise NotEligible("need 0 < f < 1, 1 < z1 < z2 < z3 and tol > 0")
    for z, y in zip(zs, ys):
        lo, hi = hs_pair(f, z)
        if not lo < y < hi:
            raise NotEligible("reading at z=%s is not strictly inside its Hashin-Shtrikman interval" % z)
    if phi(f, zs, ys, Fr(0)) <= 0:
        raise NotEligible("the readings do not violate transformed concavity; this face gives L = 0")

    middle_limit = hs_pair(f, zs[1])[1] - ys[1]
    limit = min(ys[0] - hs_pair(f, zs[0])[0], middle_limit, ys[2] - hs_pair(f, zs[2])[0])
    # At the middle pole phi tends to minus infinity. Otherwise phi(limit) is finite.
    if limit < middle_limit and phi(f, zs, ys, limit) >= 0:
        raise NotEligible("the first contact lies outside the open active-face interval")

    step = tol / 2
    while True:
        result = attempt(f, zs, ys, tol, step, limit)
        if result is not None:
            L, (a, b, volumes, readings, U) = result
            break
        step /= 2
    x1, x2, x3 = (xi(z) for z in zs)
    S = lambda v: "%d/%d" % (v.numerator, v.denominator)
    return {
        "problem": {"fraction": S(f), "contrasts": [S(z) for z in zs], "readings": [S(y) for y in ys],
                    "tolerance": S(tol), "error": "max_i |s(z_i) - y_i| over one isotropic binary geometry"},
        "bracket": {"L": S(L), "U": S(U), "gap": S(U - L)},
        "lower_certificate": {
            "kind": "transformed concavity at three same-side contrasts",
            "lambda": S((x3 - x2) / (x3 - x1)),
            "face_values": [S(p_transform(f, zs[0], ys[0] - L)), S(p_transform(f, zs[1], ys[1] + L)),
                            S(p_transform(f, zs[2], ys[2] - L))],
            "phi_L": S(phi(f, zs, ys, L)),
        },
        "upper_witness": {
            "kind": "assemblage of four-layer coated balls, regions from the centre: 1, z, 1, z",
            "line": {"a": S(a), "b": S(b)},
            "volumes": [S(v) for v in volumes],
            "readings": [S(r) for r in readings],
            "signed_errors": [S(r - y) for r, y in zip(readings, ys)],
        },
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fraction", required=True)
    ap.add_argument("--contrasts", nargs=3, required=True)
    ap.add_argument("--readings", nargs=3, required=True)
    ap.add_argument("--tol", required=True)
    ap.add_argument("--out")
    args = ap.parse_args()
    try:
        cert = bracket(args.fraction, args.contrasts, args.readings, args.tol)
    except (NotEligible, ValueError, ZeroDivisionError) as err:
        raise SystemExit("not eligible for the concavity-face shortcut: %s" % err)
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(json.dumps(cert, indent=1) + "\n")
    b, w = cert["bracket"], cert["upper_witness"]
    print("Certified interval", (b["L"], b["U"]))
    print("Gap", b["gap"])
    print("Ball volumes from the centre", w["volumes"])
    print("Signed errors", w["signed_errors"])


if __name__ == "__main__":
    main()
