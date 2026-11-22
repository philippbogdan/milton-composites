"""Rational certificate for the scalar and Hall tests near contrast 25."""

from fractions import Fraction as F
from math import isqrt

import sympy as sp


DELTA = F(3, 625)
U = F(71, 10000)
D = F(57, 50)
I2 = F(139, 100)


def sqrt_upper(x):
    scale = 10**14
    return F(1+isqrt(x.numerator*scale**2//x.denominator), scale)


def weight_bound():
    s = sp.symbols("s")
    den = 4*D*(s+U)**3
    num = s*(s+F(1, 24))**2*(2*D**2*(s+U)**2+2*D*(s+U)+1)
    P = sp.Poly(I2*den-num, s)
    assert P.eval(0) > 0 and P.eval(1) > 0 and P.count_roots(0, 1) == 0
    # Above t=1, b*d is chosen as the time scale and b<=1/t.
    # All three rational summands of the resulting bound decrease on t>=1.
    eta = F(1, 24)
    assert U < eta and 3*U+U*eta < 2*eta


def check_box(lo, hi):
    cmin, cmax = F(24), 24+DELTA
    tlo = 1/(3*(1-lo))-1/cmin
    thi = 1/(3*(1-hi))-1/cmax
    alo, ahi = 3*tlo-1, 3*thi-1
    # Jensen bounds the conditional second moment below by t times the trace.
    # Use t-a=1-2t to preserve the dependence on t.
    left = alo*(1-2*thi)
    error = (1+cmax*thi)*sqrt_upper(I2*DELTA/(4*cmin*(cmin+1)))
    right = 4*ahi*U + 8*ahi*error + 6*U**2 + 24*U*error + 26*error**2
    return left-right


def main():
    weight_bound()
    # P_C(0.197), P_C(0.203) are positive even at the largest C;
    # its vertex lies between them at both endpoints.
    lo, hi, C = F(197, 1000), F(203, 1000), 24+DELTA
    for x in (lo, hi):
        assert 3*x*x-x+3*(1-x)**2/C > 0
    assert lo < (C+6)/(6*(C+1)) <= F(1, 5) < hi
    n = 64
    step = (hi-lo)/n
    gap = min(check_box(lo+i*step, lo+(i+1)*step) for i in range(n))
    assert gap > 0
    assert DELTA/(24+DELTA) == F(1, 5001)
    assert DELTA**2/(24*24*100) == F(4, 10**10)
    f = b = F(1, 2)
    assert 1+24/b+DELTA == F(490048, 10000)
    assert f*b*DELTA/600 == F(2, 10**6)
    print(f"Verified {n} boxes, smallest winding margin {float(gap):.9g}.")
    print("Every unrestricted laminate has scalar ratio at most 3 through z=25.0048.")
    print("In that window a physical Hall inversion requires f<1/5001 and |S|<4e-10.")


def oblique_hall_tree():
    from verify_upper_hall_equality import layer

    # Rounded version of Fable's oblique search. Nodes 0 and 1 are pure.
    # Each row uses two previously defined nodes, the left share, and a normal.
    recipe = [
        (0, 1, 2205, 8404, (-4634, -5629, -6844)),
        (2, 1, 139, 4547, (-4679, -5617, -6823)),
        (3, 1, 1, 3994, (-3489, -6634, -6620)),
        (4, 0, 3253, 9675, (4636, 5637, 6836)),
        (0, 1, 2205, 8404, (-2250, 8212, -5245)),
        (5, 6, 1327, 2096, (5356, -7929, 2906)),
        (7, 1, 141, 1444, (8537, -4907, -1744)),
        (0, 1, 2205, 8404, (4645, 5635, 6832)),
        (9, 1, 139, 4547, (1546, 1866, 2289)),
        (10, 1, 1, 3994, (3900, 6818, 6189)),
        (11, 0, 3253, 9675, (-4636, -5637, -6836)),
        (0, 1, 2205, 8404, (8279, -5505, -1075)),
        (12, 13, 1327, 2096, (-6442, 7442, -1767)),
        (14, 1, 141, 1444, (-1440, 8092, -5695)),
        (8, 15, 1, 2, (6593, 2960, -6911)),
    ]
    tree = ["high", "low"]
    for left, right, num, den, normal in recipe:
        tree.append(layer(tree[left], tree[right], sp.Rational(num, den), normal))
    return tree[-1]


def hall_inverting_tree():
    from verify_upper_hall_equality import fields

    tree = oblique_hall_tree()
    enclosures = (
        (F(5008, 100), F(33, 10**9), F(34, 10**9)),
        (F(50082, 1000), -F(26, 10**9), -F(25, 10**9)),
        (F(51), -F(267, 10**7), -F(266, 10**7)),
    )
    for contrast, lower, upper in enclosures:
        K, leaves = fields(tree, sp.Rational(contrast))
        active = [(vol, e) for vol, label, e in leaves if label == "high"]
        f = sum(vol for vol, _ in active)
        assert len(leaves) == 16 and F(5043, 100000) < f < F(5044, 100000)
        S = sum(vol*e.cofactor_matrix().trace() for vol, e in active)/3
        print(f"z={float(contrast):.4f}, f={float(f):.8f}, S={float(S):.10g}")
        assert lower < S < upper


def sphere_pairs():
    cmax = 24+DELTA
    # Any scalar crossing needs x>0.197. Use the largest physical Jensen remainder.
    assert F(1, 9)+12*(cmax/(1+cmax/3))**2/1000 < F(197, 1000)
    assert F(2, 243) < F(12, 1000)
    r = sp.symbols("r", positive=True)
    at_contact = r**3/(1+r**3)*((2*r+1)**-3+(r+2)**-3)
    poly = 4*r**6+34*r**5+125*r**4+160*r**3+125*r**2+34*r+4
    positive = 2*(r-1)**2*poly/((r+2)**3*(2*r+1)**3*(r**2-r+1))
    assert sp.cancel(1-27*at_contact-positive) == 0
    print("Dilute pairs of conducting balls, through contact: variance <= 2/243.")


def dilute_references():
    c = sp.symbols("c", positive=True)
    x0 = 1/(1+c/3)
    x1 = (1+2/(1+c/2))/3
    y0, y1 = x0**2, (1+2/(1+c/2)**2)/3
    share = x0/(x1-x0)-2*y0/(y1-y0)
    x, y = x0+share*(x1-x0), y0+share*(y1-y0)
    R = (c**2+10*c+18)**2/(12*(c+2)*(c+3)*(c+4))
    assert sp.cancel(y/x**2-R) == 0
    assert R.subs(c, 24) == F(19321, 6552)
    assert sp.cancel(share).subs(c, 24) == F(1469, 4448)
    onset = sp.Poly(c**4-16*c**3-188*c**2-576*c-540, c)
    assert sp.cancel(R-3-onset.as_expr()/(12*(c+2)*(c+3)*(c+4))) == 0
    assert onset.count_roots(0, sp.oo) == 1
    assert onset.eval(F(2462181, 100000)) < 0 < onset.eval(F(2462182, 100000))
    assert 0 < share.subs(c, F(12311, 500)) < 1
    stride = sp.factor((y1-y0)/(x1-x0))
    intercept = sp.factor(y0-stride*x0)
    u = sp.symbols("u", positive=True)
    g = lambda t: 1/t**2-stride/t
    assert sp.cancel(stride-(c**2+10*c+18)/((c+2)*(c+3))) == 0
    assert sp.cancel(intercept+3*(c+4)/((c+2)*(c+3))) == 0
    avg = (c+3-u)/2
    wanted = ((u-1)*(3*u-c-3)**2*((c+4)*u-(c+2)*(c+3))
              /(u**2*(c+2)*(c+3)*(c+3-u)**2))
    assert sp.cancel(g(u)+2*g(avg)-3*intercept-wanted) == 0
    assert sp.cancel(2*g(sp.Integer(1))-3*intercept-(12-c)/((c+2)*(c+3))) == 0
    for positive in (1-share, g(sp.Integer(1))-g(3/stride)):
        num, den = sp.cancel(positive).as_numer_denom()
        assert all(coeff > 0 for coeff in sp.Poly(num,c).shift(12).all_coeffs())
        assert all(coeff > 0 for coeff in sp.Poly(den,c).shift(12).all_coeffs())
    print("Dilute three-axis reference R(25)=19321/6552, crossing 3 by z=25.622.")


if __name__ == "__main__":
    main()
    sphere_pairs()
    dilute_references()
    hall_inverting_tree()
