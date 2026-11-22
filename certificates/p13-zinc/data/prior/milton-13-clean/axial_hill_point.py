"""Evaluate the isolated Hill extrema (122)–(123), their laminate envelopes and texture transfers."""

import itertools
import json
import sys
from fractions import Fraction

import sympy as sp

from axial_crossings import E, F0, HARM, MIX, PLANE, V
from axial_shear import evaluate as axial_endpoints
from hill_shear_slices import D, J, TRACE, axial_hill_roots, evaluate as shear_slices, kelvin


V0 = 3/sp.sqrt(2)*(E*V.T+V*E.T) - 3*V*V.T/2 + 3*PLANE/4


def rational(value):
    return sp.Rational(Fraction(value))


def moment_error(distribution):
    """Squared distance of the axis fourth moment from its spherical value."""
    moment = sp.zeros(6)
    total = sp.S.Zero
    for weight, n in distribution:
        if weight < 0 or n.shape != (3, 1) or n.dot(n) == 0:
            raise ValueError("expected nonnegative fractions and nonzero three-component axes")
        u = kelvin(n*n.T/n.dot(n))
        moment += weight*u*u.T
        total += weight
    if total != 1:
        raise ValueError("axis fractions must sum to one")
    error = moment-J/3-2*D/15
    return sp.simplify(sp.trace(error*error))


def transfer_test(constants, degree, convention):
    """The five entries are the hydrostatic diagonal, coupling/sqrt(2), and three shear entries."""
    a, h, s0, s1, s2 = map(rational, constants)
    if min(a, s1, s2, a*s0-2*h*h) <= 0:
        raise ValueError("test_axial must specify a positive-definite material")
    if type(degree) is not int or degree < 0:
        raise ValueError("degree must be a nonnegative integer")
    if convention not in ("stiffness", "compliance"):
        raise ValueError("test_convention must be stiffness or compliance")
    stiffness = convention == "stiffness"
    material = a*J+sp.sqrt(2)*h*(E*V.T+V*E.T)+s0*V*V.T+s1*MIX+s2*PLANE
    wave = sp.eye(6)[:, [2, 3, 4] if stiffness else [0, 1, 5]]
    green = wave*(wave.T*material*wave).inv()*wave.T
    b = (s0+2*s1+2*s2)/5
    acoustic = a+2*b if stiffness else 2*a+b
    mass = (4 if stiffness else 2)*h*h/acoustic
    measure = {"mass": str(mass)}
    if mass:
        center = (2 if stiffness else 1)*(s0-b)/acoustic
        spread = 2*abs(h)/acoustic
        measure.update({"center": str(center), "standard_deviation": str(spread),
                        "support": list(map(str, (center-2*spread, center+2*spread)))})
    result = {"test_convention": convention, "hydrostatic_measure_on_test_ray": measure}
    for name, proj, rank, divisor in (("bulk", J, 1, 3), ("shear", D, 5, 2)):
        z = sp.trace(proj*(material-material*green*material))
        ell = 2*sp.trace(proj*green*material)-rank
        q = sp.trace(proj*green)
        beta = sp.factor((ell+sp.sqrt(ell*ell+4*q*z))/(2*q))
        d = 1-(ell+rank-2*q*beta)/(2*rank)
        ratio = sp.simplify((d-1)/d)
        norm2 = sp.trace(proj*(material-beta*sp.eye(6))**2)
        modulus = beta/divisor if stiffness else 1/(beta*divisor)
        result[name] = {"effective_modulus": str(sp.simplify(modulus)),
                        "signed_laguerre_ratio": str(ratio),
                        "degree": degree,
                        "limiting_trial_residual_squared": str(sp.factor(ratio**(2*degree+2)*norm2))}
    return result


def evaluate(problem):
    family = problem["family"]
    if family not in ("reuss", "voigt"):
        raise ValueError("family must be reuss or voigt")
    voigt = family == "voigt"
    a, b, r = (rational(problem[name]) for name in ("a", "b", "r"))
    material = a*J+b*D+r*(V0 if voigt else F0)
    if r == 0 or not material.is_positive_definite:
        raise ValueError("expected a positive-definite, anisotropic benchmark tensor")
    c, s = (material, material.inv()) if voigt else (material.inv(), material)
    klo, khi = 1/TRACE.dot(s*TRACE), TRACE.dot(c*TRACE)/9
    mlo, mhi = 5/(2*sp.trace(D*s)), sp.trace(D*c)/10
    xstar, xneg, yneg, exponent = axial_hill_roots(a, b, r, voigt)
    kstar, mstar = (xstar/3, b/2) if voigt else (1/(3*xstar), 1/(2*b))
    out = {"family": family, "unique_hill_shear_pair": list(map(str, map(sp.simplify, (kstar, mstar)))),
           "minimum_number_of_axis_lines": 6,
           "hill_bulk_interval": list(map(str, (klo, khi))), "hill_shear_interval": list(map(str, (mlo, mhi))),
           "contact_exponent_upper_bound_on_gap": str(exponent)}
    if "axis_fractions" in problem:
        distribution = [(rational(weight), sp.Matrix(list(map(rational, axis))))
                        for weight, axis in problem["axis_fractions"]]
        error = moment_error(distribution)
        out["specified_axis_distribution"] = {"can_attain_extremum": error == 0,
                                              "fourth_moment_error_squared": str(error)}
    if "test_axial" in problem:
        out["same_texture_test"] = transfer_test(problem["test_axial"], problem.get("degree", 2),
                                                 problem.get("test_convention", "stiffness"))
    if "bulk" in problem:
        k = rational(problem["bulk"])
        if k < klo or k > khi:
            out["at_prescribed_bulk"] = {"excluded_by": "Hill bulk interval"}
        elif sp.simplify(k-kstar) == 0:
            out["at_prescribed_bulk"] = {"sharp_shear_at_extremum": str(mstar)}
        else:
            host = klo if k < kstar else khi
            x, xhost = (3*k, 3*host) if voigt else (1/(3*k), 1/(3*host))
            ratio = sp.simplify((x-xstar)*(xhost-xneg)/((x-xneg)*(xhost-xstar)))
            ylow = 2*mlo if voigt else 1/(2*mhi)
            v = ratio**exponent*(ylow-b)/(ylow-yneg)
            envelope = sp.factor((b-yneg*v)/(1-v))
            gap = (b-envelope)/2 if voigt else (1/envelope-1/b)/2
            out["at_prescribed_bulk"] = {"bulk": str(k), "sharp_shear_gap_strictly_positive": True,
                                         "sharp_shear_gap_upper_bound": str(sp.simplify(gap))}
    return out


def check_gradient_symbol():
    # Flatten Sym^4 as columns indexed by symmetric triples.
    triples = list(itertools.combinations_with_replacement(range(3), 3))
    quadruples = list(itertools.combinations_with_replacement(range(3), 4))
    coords = sp.symbols("k:15")
    lookup = dict(zip(quadruples, coords))
    normal = sp.Matrix([0, 0, 1])

    def column(triple):
        return sp.Matrix([lookup[tuple(sorted((i, *triple)))] for i in range(3)])

    def spherical_column(triple):
        j, k, l = triple
        return sp.Matrix([int(i == j and k == l)+int(i == k and j == l)+int(i == l and j == k)
                          for i in range(3)])/15

    cols = [column(t) for t in triples]
    avg = [spherical_column(t) for t in triples]
    conditions = [normal.dot(avg[i].cross(cols[j])+cols[i].cross(avg[j]))
                  for i, j in itertools.combinations(range(len(triples)), 2)]
    null = sp.linear_eq_to_matrix(conditions, coords)[0].nullspace()
    if len(null) != 1 or null[0] != sp.eye(15).col(quadruples.index((2, 2, 2, 2))):
        raise ArithmeticError("fourth-derivative recovery symbol failed")


def check_examples():
    check_gradient_symbol()
    phi = (1+sp.sqrt(5))/2
    lines = [(0, 1, phi), (0, -1, phi), (1, phi, 0), (-1, phi, 0), (phi, 0, 1), (phi, 0, -1)]
    if moment_error([(sp.Rational(1, 6), sp.Matrix(n)) for n in lines]) != 0:
        raise ArithmeticError("six-axis icosahedral realization failed")
    coordinates = [sp.eye(3).col(i) for i in range(3)]
    diagonals = [sp.Matrix([1, j, k]) for j, k in itertools.product([-1, 1], repeat=2)]
    if (moment_error([(sp.Rational(1, 3), n) for n in coordinates]) != sp.Rational(2, 15)
            or moment_error([(sp.Rational(2, 15), n) for n in coordinates]
                            + [(sp.Rational(3, 20), n) for n in diagonals]) != 0):
        raise ArithmeticError("fourth moments of prescribed cubic distributions failed")
    t, factor = sp.symbols("t factor")
    for n in range(8):
        poly = sum(factor**i*sp.laguerre(i, t) for i in range(n+1))
        residual = sp.expand(1-(1-factor)*poly-factor*sp.integrate(poly, (t, 0, t)))
        laguerre = sp.laguerre(n+1, t)
        moment = sum(c*sp.factorial(j) for (j,), c in sp.Poly(laguerre**2, t).terms())
        if sp.expand(residual-factor**(n+1)*laguerre) != 0 or moment != 1:
            raise ArithmeticError("Laguerre residual or exponential integral failed")
    answers = {}
    for name, b, k, bulk, expected, gap_bound in (
            ("reuss", 12, "1/4", "2/9", "1/24", "729/1116245816"),
            ("voigt", 3, "9/16", "1/2", "3/2", "13559717115/85437040875532")):
        case = {"family": name, "a": "7/2", "b": b, "r": 1, "bulk": k,
                "test_axial": [1, "1/5", "7/5", "4/5", 1], "degree": 3}
        row = evaluate(case)
        if row["unique_hill_shear_pair"] != [bulk, expected] or row["contact_exponent_upper_bound_on_gap"] != "5":
            raise ArithmeticError("unique pair or contact exponent failed")
        gap = sp.sympify(row["at_prescribed_bulk"]["sharp_shear_gap_upper_bound"])
        if gap != sp.Rational(gap_bound):
            raise ArithmeticError("finite fifth-order envelope failed")
        test = row["same_texture_test"]
        if (sp.simplify(sp.sympify(test["shear"]["effective_modulus"])-(3+23*sp.sqrt(3))/90) != 0
                or sp.simplify(sp.sympify(test["bulk"]["effective_modulus"])-(sp.sqrt(345)-9)/30) != 0):
            raise ArithmeticError("marked-texture reassignment failed")
        material = sp.Rational(7, 2)*J+b*D+(V0 if name == "voigt" else F0)
        stiffness = material if name == "voigt" else material.inv()
        general = shear_slices({"stiffness": stiffness.tolist(), "shear": expected})
        if general["at_prescribed_shear"]["conditional_bulk_interval"] != [bulk, bulk]:
            raise ArithmeticError("single-crystal shear slice failed")
        answers[name] = row
    for amplitude, reason in ((0, "Voigt shear kernel variance (130)"),
                              (-1, "axial Voigt equality test following (130)")):
        stiffness = 9*sp.eye(6)+V0-(amplitude-1)*15*HARM/8
        row = shear_slices({"stiffness": stiffness.tolist(), "shear": "9/2"})
        if row["at_prescribed_shear"].get("excluded_by") != reason:
            raise ArithmeticError("axial Voigt exclusion failed")
    # Here the sharp minimum has a unique bulk although its shear exceeds Reuss.
    constants = ["29/30", "-3/20", "23/30", "6697/5940", "99/100"]
    a, h, s0, s1, s2 = map(rational, constants)
    compliance = a*J+sp.sqrt(2)*h*(E*V.T+V*E.T)+s0*V*V.T+s1*MIX+s2*PLANE
    endpoint = axial_endpoints({"stiffness": compliance.inv().tolist()})
    probe = transfer_test(constants, 1, "compliance")
    exact_bulk = (90*sp.sqrt(77)-350)/1253
    if (not endpoint.get("unique_bulk_at_global_shear_minimum")
            or endpoint["axial_shear_interval"] != ["1/2", "1/2"]
            or sp.simplify(sp.sympify(probe["bulk"]["effective_modulus"])-exact_bulk) != 0
            or probe["shear"]["limiting_trial_residual_squared"] != "0"
            or 5/(2*sp.trace(D*compliance)) != sp.Rational(37125, 74273)):
        raise ArithmeticError("strict non-Hill minimum or unique bulk failed")
    answers["minimum_above_reuss"] = {"bulk": str(exact_bulk), "shear": "1/2", "reuss_shear": "37125/74273"}
    return answers


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
