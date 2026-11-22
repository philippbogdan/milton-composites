"""Replay a three-reading bracket in independent rational arithmetic.

Use --check-readings to verify the additional interpolation properties of
our demonstration. The search and this replay share no implementation.
"""
import argparse
import json
import sys
from fractions import Fraction as Fr
from itertools import combinations


def coat(shell, core, share):
    """Flux coefficient of a ball: core of conductivity `core` and volume share `share`, shell `shell`."""
    return shell + 3 * share * shell * (core - shell) / (3 * shell + (1 - share) * (core - shell))


def hs(f, z):
    """(phase-1 core in unit shell, unit core in phase-1 shell): the Hashin-Shtrikman pair, lower first for z > 1."""
    return coat(Fr(1), z, f), coat(z, Fr(1), 1 - f)


def P(f, z, s):
    q = 1 - f
    lower, upper = hs(f, z)
    B = (q * z + f + 2) / ((q + 2) * z + f) * (s - lower) / (upper - s)
    return B * (2 * z + 1) / 3            # B / a2(z),  a2 = 3/(2z+1)


def xi(z):
    return ((z + 2) / (3 * z)) / (Fr(3) / (2 * z + 1))   # a1/a2


def ball_reading(z, volumes):
    """Regions from the centre: 1, z, 1, z with the given volumes."""
    cond = (Fr(1), z, Fr(1), z)
    assert len(volumes) == len(cond)
    k, filled = None, Fr(0)
    for c, v in zip(cond, volumes):
        if v == 0:
            continue
        k = c if k is None else coat(c, k, filled / (filled + v))
        filled += v
    return k


def affine_volumes(f, a, b):
    q = 1 - f
    return (a * f * q / ((1 + b) ** 2 + a * f), f * q / (q + b), (1 + b) ** 2 * q / ((1 + b) ** 2 + a * f), b * f / (q + b))


def verify_data(cert, check_readings=False, output=print):
    """Check the rational lower bound and the common coating in a parsed certificate."""
    def check(name, condition, detail=""):
        if not condition:
            raise ValueError(name)
        output("  [ok] " + name + (" -- " + detail if detail else ""))

    prob = cert["problem"]
    f = Fr(prob["fraction"])
    zs = [Fr(v) for v in prob["contrasts"]]
    ys = [Fr(v) for v in prob["readings"]]
    tol = Fr(prob["tolerance"])
    L, U = Fr(cert["bracket"]["L"]), Fr(cert["bracket"]["U"])
    vol = [Fr(v) for v in cert["upper_witness"]["volumes"]]
    if len(zs) != 3 or len(ys) != 3 or len(vol) != 4 or tol <= 0:
        raise ValueError("provide exactly three contrasts, three readings, four ball volumes and a positive tolerance")
    check("0 < f < 1 and 1 < z1 < z2 < z3", 0 < f < 1 and 1 < zs[0] < zs[1] < zs[2])
    xs = [xi(z) for z in zs]
    lam = (xs[2] - xs[1]) / (xs[2] - xs[0])
    output("fraction %s, contrasts %s, readings %s, tolerance %s" % (f, [str(z) for z in zs], [str(y) for y in ys], tol))

    check("0 < lambda < 1 and xi2 = lambda*xi1 + (1-lambda)*xi3", 0 < lam < 1 and lam * xs[0] + (1 - lam) * xs[2] == xs[1],
          "lambda = %s" % lam)

    output("lower bound L = %s" % L)
    check("L >= 0", L >= 0)
    faces = (ys[0] - L, ys[1] + L, ys[2] - L)
    check("all active faces are inside the Hashin-Shtrikman intervals",
          all(hs(f, z)[0] < value < hs(f, z)[1] for z, value in zip(zs, faces)))
    p1, p2, p3 = P(f, zs[0], ys[0] - L), P(f, zs[1], ys[1] + L), P(f, zs[2], ys[2] - L)
    slack = lam * p1 + (1 - lam) * p3 - p2
    check("concavity violated on the whole open box: lam*P1 + (1-lam)*P3 - P2 >= 0", slack >= 0, "slack = %s" % slack)

    output("upper bound U = %s" % U)
    check("volumes nonnegative with sum 1", min(vol) >= 0 and sum(vol) == 1)
    check("phase-1 volume equals f exactly", vol[1] + vol[3] == f)
    got = [ball_reading(z, vol) for z in zs]
    errs = [g - y for g, y in zip(got, ys)]
    check("largest absolute error of the ball equals U", max(abs(e) for e in errs) == U,
          "signed errors %s" % [str(e) for e in errs])
    check("ball readings lie in the Hashin-Shtrikman intervals", all(hs(f, z)[0] <= g <= hs(f, z)[1] for z, g in zip(zs, got)))

    output("bracket")
    check("L <= U", L <= U)
    check("U - L < tolerance, or U = L", U - L < tol or U == L, "gap = %s" % (U - L))

    output("stored metadata against recomputed values")
    low, up = cert["lower_certificate"], cert["upper_witness"]
    check("stored gap", Fr(cert["bracket"]["gap"]) == U - L)
    check("stored lambda, face values and slack", Fr(low["lambda"]) == lam and [Fr(v) for v in low["face_values"]] == [p1, p2, p3]
          and Fr(low["phi_L"]) == slack)
    check("stored ball readings and signed errors", [Fr(v) for v in up["readings"]] == got
          and [Fr(v) for v in up["signed_errors"]] == errs)
    a, b = Fr(up["line"]["a"]), Fr(up["line"]["b"])
    check("stored line: a, b >= 0, volumes given by the closed formula, P(ball) = a + b*xi at the three contrasts",
          a >= 0 and b >= 0 and list(affine_volumes(f, a, b)) == vol
          and all(P(f, z, g) == a + b * x for z, g, x in zip(zs, got, xs)))

    if not check_readings:
        output("Verified bracket [%s, %s]" % (L, U))
        return 0

    output("Additional properties of the readings")
    check("each reading strictly inside its Hashin-Shtrikman interval", all(hs(f, z)[0] < y < hs(f, z)[1] for z, y in zip(zs, ys)))
    pts = [(Fr(1), Fr(1))] + list(zip(zs, ys))
    slopes = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(pts, pts[1:])]
    check("conductivity increasing and concave through (1,1) with initial slope at most f",
          f >= slopes[0] > slopes[1] > slopes[2] > 0, "secant slopes %s" % [str(s) for s in slopes])
    check("s(z)/z decreasing", all(a[1] / a[0] > b[1] / b[0] for a, b in zip(pts, pts[1:])))
    rpts = sorted((1 / z, 1 / y) for z, y in pts)          # effective resistivity against phase-1 resistivity
    rs = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(rpts, rpts[1:])]
    check("resistivity increasing and concave, final slope at least f", rs[0] > rs[1] > rs[2] >= f and rs[2] > 0,
          "secant slopes %s" % [str(s) for s in rs])
    ps = [P(f, z, y) for z, y in zip(zs, ys)]
    for i, j in combinations(range(3), 2):
        b = (ps[j] - ps[i]) / (xs[j] - xs[i])
        a = ps[i] - b * xs[i]
        attained = a >= 0 and b >= 0
        if attained:
            v = affine_volumes(f, a, b)
            attained = (min(v) >= 0 and sum(v) == 1 and v[1] + v[3] == f
                        and ball_reading(zs[i], v) == ys[i] and ball_reading(zs[j], v) == ys[j])
        check("readings %d and %d are attained together by one explicit four-layer ball" % (i + 1, j + 1), attained)
    check("the three readings violate transformed concavity (so D* > 0)",
          lam * ps[0] + (1 - lam) * ps[2] > ps[1])

    output("Verified the bracket [%s, %s] and the additional reading tests." % (L, U))
    return 0


def main(path, check_readings=False):
    with open(path) as stream:
        return verify_data(json.load(stream), check_readings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    parser.add_argument("--check-readings", action="store_true")
    args = parser.parse_args()
    try:
        sys.exit(main(args.certificate, args.check_readings))
    except (ValueError, KeyError, IndexError, ZeroDivisionError, OSError) as error:
        parser.exit(1, f"Certificate check failed. {error}\n")
