"""Verify the broad single-pole band by exact tensor recursion.

Run without arguments for the standard checks, or supply a rational F and U.
Use --lower F for the exact lower endpoint, and --tree to print a geometry.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from functools import cache

import sympy as sp
from sympy import QQ


@dataclass(frozen=True)
class Stack:
    normal: int
    plies: tuple


def exchange(tree, i, j):
    """Rotate a diagonal coordinate laminate by exchanging two axes."""
    if isinstance(tree, str):
        return tree
    normal = j if tree.normal == i else i if tree.normal == j else tree.normal
    return Stack(normal, tuple((share, exchange(ply, i, j)) for share, ply in tree.plies))


def rational_sign(value):
    return int(value > 0) - int(value < 0)


def coefficient_sign(value, field, radicand):
    """Exact sign in Q or the real embedding of Q(sqrt(radicand))."""
    if field == QQ:
        return rational_sign(value)
    # SymPy stores the ANP coefficients from highest to lowest degree.
    linear, constant = ([QQ.zero, QQ.zero] + value.to_list())[-2:]
    sc, sl = rational_sign(constant), rational_sign(linear)
    if not sc or not sl or sc == sl:
        return sc or sl
    return sc * rational_sign(constant**2 - radicand * linear**2)


def positive_root_field(radicand):
    root = sp.sqrt(QQ.to_sympy(radicand))
    if root.is_Rational:
        return QQ, QQ.from_sympy(root)
    field = QQ.algebraic_field(root)
    return field, field.unit


def geometry(f, r=None, *, trace_only=False):
    f = QQ(f.numerator, f.denominator)
    if r is None:
        radicand = 9*f**2 + 18*f + 25
        field, radical = positive_root_field(radicand)
        f = field.convert(f, QQ)
        r = (23 - 9*f - radical)/36
        ell = 2*(f + 3*r - 1) - 1
    else:
        r = QQ(r.numerator, r.denominator)
        h = f + 3*r - 1
        a = (h-r)*(1-h-r)
        radicand = a**2 + 2*(1-r)*h*a
        if radicand < 0 or not 0 < r < 1:
            raise ValueError("The requested fraction and pole lie outside the proved band.")
        field, radical = positive_root_field(radicand)
        f, r, a = (field.convert(v, QQ) for v in (f, r, a))
        ell = (radical - a)/(2*(1-r))

    one = field.one
    h = f + 3*r - one
    t, w = one-h, h-r
    b = h-t
    a = w*(t-r)
    boundary = 18*r**2 + (9*f-23)*r + f**2 - 6*f + 7
    positive = (f, one-f, w, h-b, one-h)
    nonnegative = (r-w, t-r, b, -boundary, ell)
    if (any(coefficient_sign(v, field, radicand) <= 0 for v in positive)
            or any(coefficient_sign(v, field, radicand) < 0 for v in nonnegative)):
        raise ValueError("The requested fraction and pole lie outside the proved band.")
    k = h - ell
    eta = (one+w-2*k) / (2*h-r-k)
    assert not (2*(one-r)*ell**2 + 2*a*ell - h*a)
    assert not (eta*h*w - 2*(one-r)*ell)

    def stack(normal, *plies):
        if sum((x for x, _ in plies), field.zero) != one:
            raise ArithmeticError("Layer shares do not sum to one.")
        if any(coefficient_sign(x, field, radicand) < 0 for x, _ in plies):
            raise ArithmeticError("Negative layer share.")
        present = tuple((x, node) for x, node in plies if x)
        return present[0][1] if len(present) == 1 else Stack(normal, present)

    def pair(normal, x, first, second):
        return stack(normal, (x, first), (one-x, second))

    x, y, z = range(3)
    simple_z = pair(z, h, "P1", "P2")
    inner = pair(x, w/h, simple_z, "P2")
    middle = pair(y, ell/r, simple_z, inner)
    outer = pair(z, eta, middle, "P2")
    matched = pair(x, one/2, outer, exchange(outer, y, z))
    simple_x = pair(x, one-r, "P1", "P2")
    upper = pair(y, (k-r)/(k-ell), simple_x, matched)

    # Splitting each ply between two orientations in the final stack gives
    # equal x and y entries while retaining the pole match along z.
    simple_share = (k-r)/(k-w)
    upper_share = one-simple_share
    uniaxial = stack(z, (simple_share/2, simple_x), (simple_share/2, exchange(simple_x, x, y)),
                    (upper_share/2, upper), (upper_share/2, exchange(upper, x, y)))
    if trace_only:
        return field, f, r, uniaxial
    one_third = pair(z, one/3, exchange(uniaxial, x, z), exchange(uniaxial, y, z))
    isotropic = pair(x, one/2, one_third, exchange(one_third, y, z))
    return field, f, r, isotropic


def evaluate_tree(field, tree):
    """Compute phase fraction and all diagonal entries from the pure leaves."""
    response = field.frac_field("z")
    z, = response.gens

    def embed(value):
        return response.convert(value, field)

    @cache
    def evaluate(ply):
        if ply == "P1":
            return field.one, (z, z, z)
        if ply == "P2":
            return field.zero, (response.one,) * 3
        children = [(share, *evaluate(child)) for share, child in ply.plies]
        fraction = sum((share*c for share, c, _ in children), field.zero)
        entries = []
        for i in range(3):
            if i == ply.normal:
                inverse = sum((embed(s)/entries_[i] for s, _, entries_ in children),
                              response.zero)
                entry = response.one / inverse
            else:
                entry = sum((embed(s)*entries_[i] for s, _, entries_ in children),
                            response.zero)
            entries.append(entry)
        return fraction, tuple(entries)

    fraction, entries = evaluate(tree)
    return response, fraction, entries


def check_tensor(field, f, r, tree):
    response, computed_f, entries = evaluate_tree(field, tree)
    s = response.gens[0] - response.one
    f_coefficient = response.convert(f, field)
    r_coefficient = response.convert(r, field)
    target = 1 + f_coefficient*s - f_coefficient*(1-f_coefficient)*s**2/(3*(1+r_coefficient*s))
    if computed_f != f or any(entry - target for entry in entries):
        raise ArithmeticError("Tensor or phase-fraction verification failed.")


def check_identities():
    f, r, ell = sp.symbols("f r ell")
    h = f+3*r-1
    t, w = 1-h, h-r
    b, k = h-t, h-ell
    a = w*(t-r)
    phi = 2*(1-r)*ell**2 + 2*a*ell - h*a
    boundary = 18*r**2 + (9*f-23)*r + f**2-6*f+7
    eta = (1+w-2*k)/(2*h-r-k)
    upper_share = (k-r)/(k-ell)
    simple_share = (k-r)/(k-w)
    checks = [
        sp.discriminant(boundary, r) - (9*f**2+18*f+25),
        phi.subs(ell, b) + (w+b)*boundary,
        (w+ell)*(eta*h*w - 2*(1-r)*ell) + phi,
        (1-eta)*(w+ell) - (b-ell),
        eta*t + (1-eta)*(1+w-k) - k,
        upper_share*ell + (1-upper_share)*k - r,
        upper_share*k + (1-upper_share)*ell - w,
        simple_share*w + (1-simple_share)*k - r,
    ]
    if any(sp.cancel(expr) != 0 for expr in checks):
        raise ArithmeticError("A general matching or band-boundary identity failed.")


def tree_json(tree, field):
    if isinstance(tree, str):
        return tree
    return {"n": "xyz"[tree.normal],
            "plies": [[str(field.to_sympy(share)), tree_json(ply, field)]
                      for share, ply in tree.plies]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", metavar="N", type=Fraction, nargs="*",
                        help="phase-1 fraction F followed by pole U")
    parser.add_argument("--lower", metavar="F", type=Fraction, help="use the exact lower endpoint at F")
    parser.add_argument("--tree", action="store_true", help="export the geometry for one requested point")
    args = parser.parse_args()
    if args.lower is not None:
        if args.parameters:
            parser.error("Use --lower F alone, or with --tree.")
        samples = [(args.lower, None)]
    elif args.parameters:
        if len(args.parameters) != 2:
            parser.error("Supply both the phase-1 fraction F and the pole U.")
        samples = [tuple(args.parameters)]
    elif args.tree:
        parser.error("A tree export requires F and U, or --lower F.")
    else:
        samples = [(Fraction(1, 4), None)]
        samples += [(Fraction(f), Fraction(r)) for f, r in [
            ("1/4", "17/40"), ("1/4", "3/7"), ("1/4", "7/16"),
            ("2/5", "17/45"), ("2/5", "39/100"), ("7/10", "3/10")
        ]]
    check_identities()
    if not args.tree:
        print("General matching and band-boundary polynomial identities verified.")
    for f, r in samples:
        try:
            field, phase_fraction, pole, tree = geometry(f, r)
        except ValueError as error:
            parser.error(str(error))
        check_tensor(field, phase_fraction, pole, tree)
        if args.tree:
            print(json.dumps(tree_json(tree, field)))
        else:
            pole_label = field.to_sympy(pole) if r is None else r
            print(f"f={f}, u={pole_label}: physical shares, volume fraction, and all three contrast functions verified.")


if __name__ == "__main__":
    main()
