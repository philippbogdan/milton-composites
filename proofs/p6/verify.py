"""Verify the quarter-fraction interval and export its laminate geometries."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache

import sympy as sp


def matching_data(f, r):
    h = f + 3 * r - 1
    t = 1 - h
    b = h - t
    w = h - r
    g = (t - r) / (t - b)
    mu = (t - r) / (t - w)
    target = 2 * t**2 * g
    coupling = (r - w) / (t - b)
    d0 = (target - (1 - mu) * (1 - g) * h * b) / mu
    capacity = w * (1 - w) + coupling * b * (1 - b)
    split = d0 / capacity
    e = split * b * (1 - b)
    d = split * w * (1 - w)

    def difference(x):
        lam = (t - x) / (t - b)
        y = (1 - x) * b - lam * e
        z = g * ((1 - x) * t - (1 - lam) * e) + (1 - g) * (h * (h - x) - y)
        return z - (1 - x) * w + (r - x) * d / (r - w)

    return h, t, b, w, g, mu, d, e, d0, capacity, difference(w), difference(r)


@dataclass(frozen=True)
class Stack:
    axis: str
    plies: tuple


def stack(axis, *plies):
    assert sum(share for share, _ in plies) == 1
    assert all(share >= 0 for share, _ in plies)
    positive = tuple((share, ply) for share, ply in plies if share)
    return positive[0][1] if len(positive) == 1 else Stack(axis, positive)


def pair(axis, share, first, second):
    return stack(axis, (share, first), (1 - share, second))


def simple(axis, share):
    return pair(axis, share, "P1", "P2")


def block_g(i, j, k, center, m, n, v):
    first = pair(k, v / (m * (1 - m)), simple(j, 1 - m), simple(i, 1 - m))
    second = pair(j, v / (n * (1 - n)), simple(k, 1 - n), simple(i, 1 - n))
    return pair(i, (n - center) / (n - m), first, second)


def exchange(tree, first, second):
    if isinstance(tree, str):
        return tree
    axis = {first: second, second: first}.get(tree.axis, tree.axis)
    return Stack(axis, tuple((s, exchange(p, first, second)) for s, p in tree.plies))


@cache
def evaluate(tree, z):
    """Return fraction and three entries using the actual laminate means."""
    if isinstance(tree, str):
        entry = z if tree == "P1" else F(1)
        return F(tree == "P1"), (entry,) * 3
    children = [(share, *evaluate(child, z)) for share, child in tree.plies]
    fraction = sum(share * f for share, f, _ in children)
    entries = []
    for j, axis in enumerate("xyz"):
        if axis == tree.axis:
            entry = 1 / sum(share / k[j] for share, _, k in children)
        else:
            entry = sum(share * k[j] for share, _, k in children)
        entries.append(sp.cancel(entry) if isinstance(z, sp.Basic) else entry)
    return fraction, tuple(entries)


def isotropize(tree):
    # At s=1 the entries have the same affine dependence on their q_j.
    _, values = evaluate(tree, F(2))
    low, middle, high = sorted(range(3), key=values.__getitem__)
    if values[low] == values[high]:
        return tree
    mean = sum(values) / 3
    share = (values[high] - mean) / (values[high] - values[low])
    i, j, k = ("xyz"[index] for index in (low, middle, high))
    first = pair(j, share, tree, exchange(tree, i, k))
    return pair(i, F(1, 2), first, exchange(first, j, k))


def block_b(h, x, y):
    t = 1 - h
    b = h - t
    initial = pair("z", b / h, simple("y", h), "P2")
    simple_share = (h - x) / t
    z_share = simple_share * y / (h * (h - x))
    return stack("x", (1 - simple_share, initial),
                 (simple_share - z_share, simple("y", h)), (z_share, simple("z", h)))


def geometry(f, r):
    h = f + 3*r - 1
    if not (0 < f < 1 and 0 < 2*h-1 < h-r < r < 1-h < h < 1):
        raise ValueError("The ordering of layer parameters in (7) does not hold.")
    h, t, b, w, g, mu, d, e, d0, capacity, dw, dr = matching_data(f, r)
    if not (0 <= d0 <= capacity and dw >= 0 > dr):
        raise ValueError("Parameters lie outside the sufficient region in EIGHT_STAGES.md.")
    a = (r * dw - w * dr) / (dw - dr)

    def block_a(x):
        lam = (t - x) / (t - b)
        y = (1 - x) * b - lam * e
        return pair("y", g, block_g("x", "y", "z", x, b, t, e), block_b(h, x, y))

    lower = pair("z", mu, block_g("x", "z", "y", a, w, r, d), block_a(a))
    upper = exchange(block_a(r), "x", "z")
    return isotropize(pair("x", (t - r) / (t - a), lower, upper))


def seven_stage_polynomial(r):
    return 129375*r**4 - 255000*r**3 + 187050*r**2 - 60360*r + 7223


def geometry_at_fraction(f, r):
    if f != F(2, 5) or not (F(17, 45) <= r < F(2, 5)) or seven_stage_polynomial(r) < 0:
        return geometry(f, r)
    h = f + 3*r - 1
    t, b, w = 1-h, 2*h-1, h-r
    delta = r-w
    g = (t-r)/(t-b)
    target = 2*t**2*g
    low = (r*target + delta*w*t) / (target + delta*(1-r+t))
    high = h-low
    upper = pair("y", g, simple("x", 1-r), block_b(h, r, (1-r)*b))
    inner = block_g("y", "z", "x", r, low, high, t*(high-low))
    lower = pair("x", delta/(r-low), inner, simple("z", 1-low))
    return isotropize(pair("z", (t-r)/(t-low), lower, upper))


def as_json(tree):
    if isinstance(tree, str):
        return tree
    return {"n": tree.axis, "plies": [[str(s), as_json(p)] for s, p in tree.plies]}


def check_interval():
    r, y = sp.symbols("r y")
    lower = 142848*r**4 - 310016*r**3 + 248544*r**2 - 87420*r + 11399
    upper = 864*r**3 - 1440*r**2 + 806*r - 149
    w_sign = 2592*r**3 - 4228*r**2 + 2255*r - 394
    r_sign = 288*r**2 - 332*r + 89
    den = (16*r - 7) * (36*r - 17)
    *_, d0, capacity, dw, dr = matching_data(sp.Rational(1, 4), r)
    for lhs, rhs in [
        (2*den*d0, 5*(2*r - 1)*upper),
        (16*den*(capacity - d0), -lower),
        (2*den*dw, 5*(2*r - 1)*w_sign),
        (8*(36*r - 17)*dr, 5*(2*r - 1)*r_sign),
    ]:
        assert sp.cancel(lhs - rhs) == 0
    polys = [lower, upper, w_sign, r_sign]
    expected = [[1, -1, -1, -1, -1], [-1, -1, -1, 1], [-1]*4, [-1]*3]
    for poly, signs in zip(polys, expected):
        denominator = 1000 * (1 + y)
        transformed = denominator**sp.degree(poly, r) * poly.subs(r, (427 + 430*y)/denominator)
        coeffs = sp.Poly(sp.cancel(transformed), y).all_coeffs()[::-1]
        assert [sp.sign(v) for v in coeffs] == signs
        assert poly.subs(r, sp.Rational(3, 7)) < 0
    print("Exact quarter-fraction interval identities and polynomial signs verified.")


def check_two_fifths():
    r, y = sp.symbols("r y")
    f = sp.Rational(2, 5)
    h, t, _, w, g, _, _, _, d0, cap, dw, dr = matching_data(f, r)
    delta = r-w
    target = 2*t**2*g
    denominator = target + delta*(1-r+t)
    low = (r*target + delta*w*t)/denominator
    beta = seven_stage_polynomial(r)
    seven_stage_bound = 4*(15*r-8)**2*(25*r**2-30*r+12)*beta / (15625*(45*r-19)**2)
    assert sp.cancel(denominator**2*(low*(1-low) - t*(h-2*low)) - seven_stage_bound) == 0
    assert sp.cancel((1-r)*w-target - (7-10*r)*(11-25*r)*(45*r-17)/(25*(19-45*r))) == 0
    assert beta.subs(r, sp.Rational(27,70)) > 0 > beta.subs(r, sp.Rational(387,1000))
    u3 = 1350*r**3 - 2115*r**2 + 1094*r - 185
    u4 = 348750*r**4 - 682625*r**3 + 491475*r**2 - 154815*r + 18047
    w3 = 20250*r**3 - 30275*r**2 + 14710*r - 2333
    den = (5*r-2)*(45*r-19)
    for lhs, rhs in [
        (20*den*d0, (25*r-11)*u3),
        (100*den*(cap-d0), -u4),
        (100*den*dw, (25*r-11)*w3),
        (25*(45*r-19)*dr, (10*r-7)*(25*r-11)*(45*r-17)),
    ]:
        assert sp.cancel(lhs-rhs) == 0
    left, right = sp.Rational(27,70), sp.Rational(19459,50000)
    for poly, signs in [(u3, [-1]*4), (u4, [-1]*5), (w3, [-1,-1,-1,1])]:
        changed = (1+y)**sp.degree(poly,r) * poly.subs(r, (left+right*y)/(1+y))
        coeffs = sp.Poly(sp.cancel(changed),y).all_coeffs()[::-1]
        assert [sp.sign(c) for c in coeffs] == signs
    print("Exact two-fifths interval identities and polynomial signs verified.")


def check_tensors():
    z = sp.Symbol("z", positive=True)
    samples = [(F(1, 4), r) for r in (F(107, 250), F(3, 7), F(429, 1000))]
    samples += [(F(2, 5), r) for r in (F(17, 45), F(19, 50), F(389, 1000))]
    for f, r in samples:
        tree = geometry_at_fraction(f, r)
        actual_fraction, entries = evaluate(tree, z)
        s = z - 1
        expected = 1 + f*s - f*(1-f)*s**2 / (3*(1+r*s))
        assert actual_fraction == f
        assert all(sp.cancel(k - expected) == 0 for k in entries)
        print(f"f={f}, u={r}: all three entries equal {sp.factor(expected)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=F, metavar="U", help="export the full tree at rational U")
    parser.add_argument("--fraction", type=F, default=F(1, 4), help="phase-1 fraction for export")
    args = parser.parse_args()
    if args.tree is None:
        check_interval()
        check_two_fifths()
        check_tensors()
    else:
        try:
            tree = geometry_at_fraction(args.fraction, args.tree)
        except ValueError as error:
            parser.error(str(error))
        print(json.dumps(as_json(tree)))
