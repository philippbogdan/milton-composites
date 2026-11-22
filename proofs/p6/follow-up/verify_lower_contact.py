"""Check the lower-contact construction directly on lamination tensors."""

from fractions import Fraction as F

import sympy as sp


def stack(normal, plies):
    """Return the phase fraction and the three scalar tensor entries."""
    assert sum(share for share, _ in plies) == 1
    assert all(0 <= share <= 1 for share, _ in plies)
    fraction = sum(share * material[0] for share, material in plies)
    entries = []
    for axis in range(3):
        if axis == normal:
            entries.append(1 / sum(share / material[1][axis] for share, material in plies))
        else:
            entries.append(sum(share * material[1][axis] for share, material in plies))
    return fraction, tuple(entries)


def pair(normal, share, first, second):
    return stack(normal, [(share, first), (1 - share, second)])


def check_tensor(v, contrast):
    denominator = 2 - v - 2 * v**2
    k = (1 - 2 * v) / denominator
    h = (1 + v) * k
    l = h - k
    t = 1 - h
    delta = t - h
    pole = (1 + v) * (1 - 2 * v) * (2 * v**2 - v + 2) / (2 * (2 * v**2 + 1) * denominator)
    fraction = 1 + h - 3 * pole
    alpha = (h - pole) / l
    gamma = (k - l) / k
    normal = (1 - k) * l
    target = ((pole + k - h) * delta - (1 - alpha) * t * l) / alpha
    split = (target - gamma * t * l) / ((1 - gamma) * k * (1 - k))
    phase1 = F(1), (contrast,) * 3
    phase2 = F(0), (F(1),) * 3

    def simple(axis, share):
        return pair(axis, share, phase1, phase2)

    def high(axis, other, last, a, b):
        total = (t - b) / t
        proportion = t * (h - b) / (h * (t - b))
        material = stack(last, [
            (total * (1 - proportion), simple(other, t)),
            (total * proportion, simple(axis, t)),
            (1 - total, phase2),
        ])
        return pair(other, (a + b - h) / b, material, simple(axis, t))

    initial = stack(0, [
        (gamma, high(0, 1, 2, k, k)),
        ((1 - gamma) * (1 - split), simple(1, 1 - k)),
        ((1 - gamma) * split, simple(2, 1 - k)),
    ])
    q = (normal, target, initial[0] * h - normal - target)
    s = contrast - 1
    for axis, coefficient in enumerate(q):
        assert initial[1][axis] == (1 + (initial[0] + k)*s + coefficient*s*s) / (1 + k*s)
    material = pair(0, alpha, initial, high(0, 1, 2, k, k))
    material = pair(1, alpha, material, high(1, 0, 2, pole, k))
    volume, entries = pair(2, alpha, material, high(2, 0, 1, pole, pole))
    assert volume == fraction
    assert sum(entries) / 3 == 1 + fraction*s - fraction*(1 - fraction)*s*s/(3*(1 + pole*s))
    assert entries[2] == (1 + (fraction + pole)*s + (2*pole-h)*delta*s*s) / (1 + pole*s)


def check_eliminants():
    v, r = sp.symbols("v r")
    denominator = 2 * (2*v**2 + 1) * (2 - v - 2*v**2)
    frac_numerator = v*(1-v)*(2*v+1)*(2*v+5)
    pole_numerator = (1+v)*(1-2*v)*(2*v**2-v+2)
    expected = [
        (sp.Rational(1, 4), 6144*r**4-13408*r**3+10624*r**2-3630*r+453),
        (sp.Rational(3, 4), 6144*r**4-6944*r**3+2720*r**2-426*r+23),
    ]
    for fraction, polynomial in expected:
        resultant = sp.resultant(frac_numerator - fraction*denominator,
                                 pole_numerator - r*denominator, v)
        assert sp.Poly(resultant, r).monic() == sp.Poly(polynomial, r).monic()


def check_seven_stages(m, contrast):
    r = (1-m-4*m*m)/(2*(1+m)*(1-2*m*m))
    h = (1+m)*r
    t, w = 1-h, h-r
    a = r*(t-h)/(2*t-r)
    p = h-a
    phase1, phase2 = (F(1), (contrast,)*3), (F(0), (F(1),)*3)

    def simple(i, c):
        return pair(i, c, phase1, phase2)

    def high(i, j, n, b, c):
        total = (t-c)/t
        proportion = t*(h-c)/(h*(t-c))
        coarse = stack(n, [
            (total*(1-proportion), simple(j, t)),
            (total*proportion, simple(i, t)),
            (1-total, phase2),
        ])
        return pair(j, (b+c-h)/c, coarse, simple(i, t))

    lower = pair(0, w/p, simple(1, 1-r), high(0, 1, 2, r, p))
    upper = high(2, 0, 1, r, r)
    volume, entries = pair(2, (h-r)/(h-p), lower, upper)
    assert volume == m*(1-m)*(8*m+5)/(2*(1+m)*(1-2*m*m))
    s = contrast-1
    assert sum(entries)/3 == 1+volume*s - volume*(1-volume)*s*s/(3*(1+r*s))


if __name__ == "__main__":
    for v in [F(1, 10), F(1, 6), F(2, 5), F(49, 100)]:
        for contrast in [F(1, 9), F(2), F(17)]:
            check_tensor(v, contrast)
    for m in [F(1, 10), F(1, 4), F(3, 8)]:
        for contrast in [F(1, 9), F(2), F(17)]:
            check_seven_stages(m, contrast)
    check_eliminants()
    print("All rational lamination and elimination checks passed.")
