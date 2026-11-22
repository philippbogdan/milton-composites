"""Check the reflected interval and export two-phase trees at f=1/4."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path

import sympy as sp
from sympy import QQ

from verify import Stack, as_json, block_g, evaluate, exchange, isotropize, pair, simple, stack
import verify_band as field_laminate


def endpoint_poly(r):
    return 736*r**3 - 532*r**2 + 98*r - 5


def split_poly(r):
    return 27072*r**4 - 18528*r**3 + 3788*r**2 - 268*r + 5


def extension_poly(r):
    return 2432*r**4 - 2800*r**3 + 1140*r**2 - 221*r + 16


def extended_tree(r, swap):
    """Build the UPPER_GAP geometry over its real quadratic field."""
    if not F(79,500) <= r <= F(33,200) or not extension_poly(r) <= 0 <= endpoint_poly(r):
        raise ValueError("The requested pole is outside the nine-stage reflected intervals.")
    r = QQ(r.numerator, r.denominator)
    aa = 256*r**2-128*r+40
    bb = -5120*r**3+3776*r**2-848*r+50
    cc = 6912*r**4-5760*r**3+1536*r**2-152*r+5
    disc = bb**2-4*aa*cc
    field, radical = field_laminate.positive_root_field(disc)
    r, aa, bb = (field.convert(v, QQ) for v in (r, aa, bb))
    one = field.one
    k = (-bb-radical)/(2*aa)
    h = 3*r-one/4
    t, w, ell = one-h, h-r, h-k
    g = (k-r)/(k-ell)
    a = (k-w)*(t-h)
    e = ((one-r)*ell-a)/g
    j = (one-k)*w
    zz = (ell*((one-r)*k-(one-g)*e)+(k-ell)*t*w)/k
    sigma = (k-r)/(k-w)
    x, y, z = range(3)
    turn = field_laminate.exchange

    def layers(axis, *plies):
        assert sum((s for s, _ in plies),field.zero) == one
        assert all(field_laminate.coefficient_sign(s,field,disc) >= 0 for s, _ in plies)
        return field_laminate.Stack(axis,tuple((s,m) for s,m in plies if s))

    def mix(axis, fraction, mat1, mat2):
        return layers(axis,(fraction,mat1),(one-fraction,mat2))

    p1, p2 = ("P2","P1") if swap else ("P1","P2")
    def ply(axis, fraction):
        return mix(axis,fraction,p1,p2)

    inner = layers(y,(ell/h,ply(z,t)),(k*(t-h)/(h*t),ply(x,t)),(k/t,p2))
    kz = mix(x,(r-ell)/k,inner,ply(z,t))
    left = mix(z,e/(ell*(one-ell)),ply(y,one-ell),ply(x,one-ell))
    right = mix(y,e/(k*(one-k)),ply(z,one-k),ply(x,one-k))
    gx = mix(x,g,left,right)
    c = mix(y,ell/k,gx,turn(kz,y,z))
    adjusted = mix(x,(j-a)/(zz-a),c,turn(c,y,z))
    m = mix(z,sigma,ply(y,one-k),adjusted)
    fine = ply(x,one-r)
    root = layers(y,(sigma/2,fine),(sigma/2,turn(fine,x,z)),
                  ((one-sigma)/2,m),((one-sigma)/2,turn(m,x,z)))
    root = turn(root,y,z)
    first = mix(z,one/3,turn(root,x,z),turn(root,y,z))
    scalar = mix(x,one/2,first,turn(first,y,z))
    f, pole = (one/4,one-r) if swap else (3*one/4,r)
    field_laminate.check_tensor(field,f,pole,scalar)
    return scalar,field


def upper_parameters(h, r):
    t, w = 1-h, h-r
    ell = r*(t-h)/(1-r+t-h)
    v = h-ell
    tau = ell/v
    normal = (1-r)*ell
    transverse = tau*(1-r)*v + (1-tau)*t*w
    matched = (1-v)*w
    q = (r-w)*(transverse+normal-matched)/(v-w)
    return ell, v, tau, normal, transverse, matched, q


def swap_phases(tree):
    if isinstance(tree, str):
        return "P2" if tree == "P1" else "P1"
    return Stack(tree.axis, tuple((share, swap_phases(ply)) for share, ply in tree.plies))


def three_quarters_tree(r):
    if not (F(41, 250) <= r <= F(89, 500) and endpoint_poly(r) <= 0 <= split_poly(r)):
        raise ValueError("The requested pole is outside the reflected interval.")
    h = 3*r-F(1, 4)
    t, w = 1-h, h-r
    d = r-w
    ell, v, tau, normal, transverse, matched, q = upper_parameters(h, r)

    fine = stack("y", (w/h, simple("z", t)), (r*(t-h)/(h*t), simple("x", t)),
                 (r/t, "P2"))
    block = pair("x", (v-w)/r, fine, simple("z", t))
    upper_inner = pair("z", tau, simple("y", 1-r), block)
    upper_mix = pair("y", (transverse-matched)/(transverse-normal), upper_inner,
                     exchange(upper_inner, "x", "z"))
    upper = pair("z", d/(v-w), upper_mix, simple("x", 1-v))

    p = (r*q+d*w*t)/(q+d*(1-r+t))
    m = h-p
    inner = block_g("y", "z", "x", r, p, m, t*(m-p))
    lower = exchange(pair("x", d/(r-p), inner, simple("z", 1-p)), "x", "z")
    return isotropize(pair("x", (v-r)/(v-p), lower, upper))


def check_identities():
    h, r = sp.symbols("h r")
    t, w = 1-h, h-r
    ell, v, _, normal, transverse, matched, q = upper_parameters(h, r)
    assert sp.cancel((v-w)*(t-h)-normal) == 0
    assert sp.cancel(q-2*h*(2*r-h)*(1-2*h)/(2*h-r)) == 0

    h = 3*r-sp.Rational(1, 4)
    t, w = 1-h, h-r
    d = r-w
    ell, v, _, normal, transverse, matched, q = upper_parameters(h, r)
    den = q+d*(1-r+t)
    p = sp.cancel((r*q+d*w*t)/den)
    e = t*(h-2*p)
    checks = [
        w-ell - (1-2*r)*(32*r-5)/(4*(5-14*r)),
        matched-normal - (1-2*r)*(5-12*r)*(32*r-5)/(16*(5-14*r)),
        transverse-matched - 6*r**2*(1-r)*(1-4*r)/((10*r-1)*(5-14*r)),
        den*(w-p) + d*endpoint_poly(r)/(8*(10*r-1)),
        p*(1-p)-e - (32*r**2-16*r+5)*split_poly(r)/(8*(14*r-5)**2*(32*r-3)**2),
    ]
    assert all(sp.cancel(difference) == 0 for difference in checks)
    points = [F(41,250), F(33,200), F(177,1000), F(89,500)]
    assert [sp.sign(endpoint_poly(a)) for a in points] == [1,-1,-1,-1]
    assert [sp.sign(split_poly(a)) for a in points] == [1,1,1,-1]
    for expression in (endpoint_poly(r), split_poly(r)):
        assert sp.diff(expression, r).subs(r, points[0]) < 0
        assert all(sp.diff(expression, r, 2).subs(r, a) < 0 for a in points[::3])
    print("Reflected interval identities, endpoint brackets and derivative signs verified.")


def check_extension():
    r, k, z = sp.symbols("r k z")
    h = 3*r-sp.Rational(1, 4)
    t, w = 1-h, h-r
    ell = h-k
    a = (k-w)*(t-h)
    b = (1-r)*ell-a
    g = (k-r)/(k-ell)
    e = b/g
    j = (1-k)*w
    normal = (1-r)*w
    high = (ell*((1-r)*k-(1-g)*e)+(k-ell)*t*w)/k
    mu = (r-w)/(k-w)
    poly = ((256*r**2-128*r+40)*k**2 + (-5120*r**3+3776*r**2-848*r+50)*k
            + 6912*r**4-5760*r**3+1536*r**2-152*r+5)
    v = 2*h**2-3*h*k-2*h-k*r+3*k
    assert sp.cancel(128*k*(k-r)*(normal-mu*(a+high-j))-poly) == 0
    assert sp.cancel(high-j-ell*(k-w)*v/(k*(k-r))) == 0
    rho_poly = extension_poly(r)
    extra = 1024*r**3-688*r**2+116*r-5
    tests = (b, (k-r)*ell*(1-ell)-(k-ell)*b, j-a, v)
    factors = (endpoint_poly(r), rho_poly, extra, sp.Integer(1))
    allowed = {sp.Poly(term, r).monic().as_expr()
               for term in (2*r-1, 4*r-1, 12*r-5, 12*r-1, 32*r-5)}
    for test, factor in zip(tests, factors):
        residual = sp.Poly(sp.cancel(sp.resultant(poly, test, k)/factor), r)
        assert {term.monic().as_expr() for term, _ in sp.factor_list(residual)[1]} <= allowed

    def signs(expr, variable, lo, hi):
        transformed = (1+z)**sp.degree(expr,variable)*expr.subs(variable, (lo+hi*z)/(1+z))
        return [sp.sign(c) for c in sp.Poly(sp.cancel(transformed), z).all_coeffs()[::-1]]

    lo, hi = sp.Rational(79,500), sp.Rational(33,200)
    for expr, expected in [(poly.subs(k,sp.Rational(1,5)), [-1]*5),
                           (endpoint_poly(r), [1,1,1,-1]), (rho_poly, [1,-1,-1,-1,-1]),
                           (extra, [1]*4)]:
        assert signs(expr,r,lo,hi) == expected
    sample = sp.Rational(4,25)
    kl, kh = sp.Rational(16548,100000), sp.Rational(16549,100000)
    assert poly.subs({r:sample,k:kl}) > 0 > poly.subs({r:sample,k:kh})
    assert all(all(s == 1 for s in signs(test.subs(r,sample),k,kl,kh)) for test in tests)
    assert rho_poly.subs(r,sp.Rational(99,625)) < 0
    print("Nine-stage extension: matching equation, resultants and physical shares verified.")


def exact_tensor(f, pole, tree):
    z = sp.Symbol("z", positive=True)
    actual_fraction, entries = evaluate(tree, z)
    s = z-1
    target = 1+f*s - f*(1-f)*s**2/(3*(1+pole*s))
    assert actual_fraction == f
    assert all(sp.cancel(entry-target) == 0 for entry in entries)


def check_extracted_tree():
    def unpack(node):
        if node in ("P1", "P2"):
            return node
        return stack(node["n"], *((F(s), unpack(p)) for s, p in node["plies"]))

    path = Path(__file__).with_name("examples") / "three_quarters_1_6_trace.json"
    scalar = isotropize(unpack(json.loads(path.read_text())))
    exact_tensor(F(3,4), F(1,6), scalar)
    exact_tensor(F(1,4), F(5,6), swap_phases(scalar))
    print("Independent extracted tree verified at u=1/6 and at the reflected u=5/6.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree", type=F, metavar="U", help="export the laminate at f=1/4, pole U")
    args = parser.parse_args()
    if args.tree is not None:
        try:
            if 1-args.tree <= F(33,200) and endpoint_poly(1-args.tree) >= 0:
                tree, field = extended_tree(1-args.tree, swap=True)
                print(json.dumps(field_laminate.tree_json(tree,field)))
                return
            tree = swap_phases(three_quarters_tree(1-args.tree))
        except ValueError as error:
            parser.error(str(error))
        exact_tensor(F(1,4), args.tree, tree)
        print(json.dumps(as_json(tree)))
        return
    check_identities()
    check_extension()
    check_extracted_tree()
    for r in (F(33,200), F(1,6), F(177,1000)):
        tree = three_quarters_tree(r)
        exact_tensor(F(3,4), r, tree)
        exact_tensor(F(1,4), 1-r, swap_phases(tree))
        print(f"All tensor entries verified at f=3/4, u={r} and f=1/4, u={1-r}.")
    for r in (F(99,625),F(4,25)):
        extended_tree(r,swap=False)
        extended_tree(r,swap=True)
        print(f"Quadratic-field tensor check passed at u={r} and u={1-r} with phases swapped.")


if __name__ == "__main__":
    main()
