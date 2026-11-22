"""Certified shear bounds at a prescribed bulk from the two hydrostatic markers."""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, TRACE, anisotropy
from translation_gap import eigenvalue_bracket


def max_eigen_upper(matrix):
    entries = np.array([[Fraction(v) for v in row] for row in matrix.tolist()], dtype=object)
    return sp.Rational(eigenvalue_bracket(entries, 5, 48)[1])


def comparison_cost(material, a, marker_squared, weights):
    """Upper bounds on p*A+q*B for an isotropic majorant A*J+B*D."""
    top = max_eigen_upper(material)
    dev = max_eigen_upper(D*material*D)
    costs = []
    for p, q in weights:
        # Add a diagonal margin to cover the hydrostatic coupling marker/sqrt(3).
        separate = p*a+q*dev+2*sp.sqrt(p*q*marker_squared/3)
        costs.append(min((p+q)*top, separate))
    return costs


def forced_fraction(c_squared, missing):
    if missing >= c_squared:
        return sp.S.Zero
    if missing < 0:
        raise ArithmeticError("a Hill deficit became negative")
    return (sp.sqrt(c_squared*(1-missing))-sp.sqrt((1-c_squared)*missing))**2


def evaluate(problem):
    c, s = [sp.Matrix(row.tolist()) for row in crystal_matrices(problem)]
    ac, bc, _ = anisotropy(c)
    ar, br, _ = anisotropy(s)
    kr, kv = 1/(3*ar), ac/3
    mur, muv = 1/(2*br), bc/2
    out = {"hill_bulk_interval": list(map(str, (kr, kv))), "hill_shear_interval": list(map(str, (mur, muv)))}
    if "bulk" in problem:
        bulk = sp.Rational(Fraction(problem["bulk"]))
        if not kr <= bulk <= kv:
            return dict(out, pair_test="excluded_by_hill_bulk")
    else:
        bulk = None
    if kr == kv:
        return dict(out, varying_bulk=False)
    qc, qr = c*TRACE-ac*TRACE, s*TRACE-ar*TRACE
    cc, rr = qc.dot(qc), qr.dot(qr)
    cosine2 = sp.factor(qc.dot(qr)**2/(cc*rr))
    cv, ch = comparison_cost(c, ac, cc, ((1, 4), (1, 2)))
    rv, rh = comparison_cost(s, ar, rr, ((1, 1), (2, 1)))
    out["hydrostatic_marker_cosine_squared"] = str(cosine2)
    out["comparison_costs"] = list(map(str, (cv, ch, rv, rh)))

    def shear_bounds(k):
        missing_s = rh*(3*ar-1/k)/rr
        missing_c = ch*(3*ac-9*k)/(2*cc)
        upper = muv-cc*forced_fraction(cosine2, missing_s)/(30*cv)
        compliance = br-rr*forced_fraction(cosine2, missing_c)/(15*rv)
        return 1/(2*compliance), upper

    out["largest_allowed_shear_at_reuss_bulk"] = str(sp.factor(shear_bounds(kr)[1]))
    out["smallest_allowed_shear_at_voigt_bulk"] = str(sp.factor(shear_bounds(kv)[0]))
    out["smallest_allowed_bulk_at_voigt_shear"] = str(sp.factor(1/(3*ar-rr*cosine2/rh)))
    out["largest_allowed_bulk_at_reuss_shear"] = str(sp.factor((3*ac-2*cc*cosine2/ch)/9))
    if bulk is not None:
        low, high = map(sp.factor, shear_bounds(bulk))
        out["at_bulk"] = {"bulk": str(bulk), "all_physical_shears_between": list(map(str, (low, high)))}
        if "shear" in problem:
            shear = sp.Rational(Fraction(problem["shear"]))
            out["at_bulk"]["pair_test"] = "excluded" if shear < low or shear > high else "within_bounds"
    return out


def check_example():
    from hill_shear_slices import J, kelvin
    from rank_one_sides import AXES, layer, rotate, wave
    a, b = sp.Integer(4), sp.S.One
    n = AXES[2]
    lift = wave(n)
    ref = a*J+b*D
    for reuss in (False, True):
        if reuss:
            t = kelvin(sp.diag(1, -1, 0))/sp.sqrt(2)
            v = sp.Matrix([(2*a+b)/(6*(a+b))]*2+[(a+2*b)/(3*(a+b)), 0, 0, 0])
            tr_basis = sp.eye(6)[:, [0, 1, 5]]
            gamma = tr_basis*(tr_basis.T*ref*tr_basis).inv()*tr_basis.T
            expected = 1/(3*(a+b))
        else:
            t = sp.eye(6).col(4)
            v = sp.Matrix([(a+5*b)/(3*(a+4*b))]*2+[(a+2*b)/(3*(a+4*b)), 0, 0, 0])
            gamma = lift*(lift.T*ref*lift).inv()*lift.T
            expected = 1/(3*(a+4*b))
        marker = t*v.T+v*t.T
        if sp.simplify(v.dot(TRACE)-1) != 0 or sp.simplify(sp.trace(D*marker*gamma*marker)-expected) != 0:
            raise ArithmeticError("incorrect optimal single-wave coefficient")
        h = sp.Rational(2, 5)
        first, other = ref+h*marker, ref-h*marker
        turn = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]]) if reuss else sp.diag(-1, -1, 1)
        if rotate(first, turn) != other:
            raise ArithmeticError("opposite variants are not rotations of one crystal")
        core = layer(first.inv(), other.inv(), sp.S.Half, n).inv() if reuss else layer(first, other, sp.S.Half, n)
        if (core-(ref-h**2*marker*gamma*marker)).applyfunc(sp.simplify) != sp.zeros(6):
            raise ArithmeticError("the optimal wave does not give the predicted physical stack")
        if sp.simplify(TRACE.dot((core.inv()-first.inv())*TRACE)) != 0:
            raise ArithmeticError("the stack lost the opposite hydrostatic equality")
    c = sp.diag(1, 1, 2, 1, 1, 1)
    data = {"stiffness": c.tolist(), "bulk": "2/5", "shear": "17/30"}
    result = evaluate(data)
    if (result["hydrostatic_marker_cosine_squared"] != "1" or
            result["at_bulk"]["pair_test"] != "excluded" or
            sp.sympify(result["largest_allowed_shear_at_reuss_bulk"]) >= sp.Rational(17, 30)):
        raise ArithmeticError("missed the opposite Hill corner")
    data["bulk"] = "4/9"
    data["shear"] = result["hill_shear_interval"][0]
    if evaluate(data)["at_bulk"]["pair_test"] != "excluded":
        raise ArithmeticError("missed the other opposite corner")
    if evaluate({"stiffness": sp.eye(6).tolist()})["varying_bulk"]:
        raise ArithmeticError("incorrect fixed-bulk case")
    n = sp.Matrix([[3, -2, 0], [-2, 4, 2], [0, 2, 5]])/4
    known = evaluate({"stiffness": sp.diag(n, 2*sp.eye(3)).tolist(), "bulk": "247/1000", "shear": "4/5"})
    if (not 0 < sp.Rational(known["hydrostatic_marker_cosine_squared"]) < 1
            or known["at_bulk"]["pair_test"] != "within_bounds"):
        raise ArithmeticError("the oblique-marker bound discarded the physical pair in (255)")
    return result


if __name__ == "__main__":
    try:
        answer = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ArithmeticError, ValueError, TypeError, KeyError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
