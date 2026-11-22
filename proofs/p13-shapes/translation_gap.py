"""Certified shear bounds (61) and (61a) for a rational orthonormal Kelvin input."""

import json
import sys
from fractions import Fraction

import numpy as np

from axis_texture import sqrt_interval
from energy_bounds import crystal_matrices, integer_matrix


I6 = np.eye(6, dtype=int)
TRACE = np.array([1, 1, 1, 0, 0, 0])
J = np.outer(TRACE, TRACE)*Fraction(1, 3)
D = I6-J


def characteristic_plus(matrix):
    """Coefficients of det(xI+matrix), highest degree first, by Newton's identities."""
    integers, den = integer_matrix(matrix)
    unit = np.eye(len(matrix), dtype=object)
    block = unit
    coefficients = [Fraction(1)]
    for k in range(1, len(matrix)+1):
        product = integers @ block
        coefficient = np.trace(product)//k
        coefficients.append(Fraction(coefficient, den**k))
        block = coefficient*unit-product
    return coefficients


def below_equal(polynomial, value):
    """Count eigenvalues below and at value when all roots are real."""
    # The coefficients of p(x-value) have exactly one sign change per positive
    # root, counting multiplicity, since the polynomial is real-rooted.
    shifted = [polynomial[0]]
    for c in polynomial[1:]:
        shifted = ([c-value*shifted[0]]
                   + [a-value*b for a, b in zip(shifted, shifted[1:])]
                   + [shifted[-1]])
    signs = [x > 0 for x in shifted if x]
    zero_order = next(k for k, x in enumerate(shifted) if x)
    return sum(a != b for a, b in zip(signs, signs[1:])), zero_order


def eigenvalue_bracket(matrix, index, bits):
    """Enclose a nonnegative ordered eigenvalue, including rational multiplicities."""
    p = characteristic_plus(matrix)
    lo, hi = Fraction(0), max(sum(abs(x) for x in row) for row in matrix)
    below, equal = below_equal(p, lo)
    if below <= index < below+equal:
        return lo, lo
    for _ in range(bits):
        mid = (lo+hi)/2
        below, equal = below_equal(p, mid)
        if below <= index < below+equal:
            return mid, mid
        if below > index:
            hi = mid
        else:
            lo = mid
    candidate = ((lo+hi)/2).limit_denominator(10**8)
    if lo <= candidate <= hi:
        below, equal = below_equal(p, candidate)
        if below <= index < below+equal:
            return candidate, candidate
    return lo, hi


def kernel_vectors(matrix):
    reduced = matrix.copy()
    row = 0
    pivots = []
    for column in range(len(matrix)):
        pivot = next((i for i in range(row, len(matrix)) if reduced[i, column]), None)
        if pivot is None:
            continue
        reduced[[row, pivot]] = reduced[[pivot, row]]
        reduced[row] = reduced[row]/reduced[row, column]
        for i in range(len(matrix)):
            if i != row:
                reduced[i] -= reduced[i, column]*reduced[row]
        pivots.append(column)
        row += 1
    basis = []
    for column in range(len(matrix)):
        if column not in pivots:
            v = np.zeros(len(matrix), dtype=object)
            v[column] = 1
            v[pivots] = -reduced[:row, column]
            basis.append(v)
    return basis


def commute(v, w):
    def split(p):
        x, y, z, yz, zx, xy = p
        return np.diag([x, y, z]), np.array([[0, xy, zx], [xy, 0, yz], [zx, yz, 0]], dtype=object)

    pv, ov = split(v)
    pw, ow = split(w)
    # A Kelvin strain is pv+ov/sqrt(2). Both rational coefficients must vanish.
    return not np.any(ov @ ow-ow @ ov) and not np.any(pv @ ow-ow @ pv+ov @ pw-pw @ ov)


def bound(material, reciprocal, tau, bits, parameter):
    translation = D-tau*J
    pencil = (D-J/tau) @ material
    rlo, rhi = eigenvalue_bracket(pencil, 1, bits)
    material_floor = max(eigenvalue_bracket(material, 0, bits)[0],
                         1/max(sum(abs(x) for x in row) for row in reciprocal))
    endpoint = max(rlo, material_floor)
    if parameter is None:
        parameters = [endpoint*i/8 for i in range(1, 9)]
    else:
        parameters = [Fraction(parameter)]
    best = None
    best_moment = None
    for t in parameters:
        translated = material-t*translation
        negative, nullity = below_equal(characteristic_plus(translated), Fraction(0))
        if t <= 0 or negative:
            raise ValueError("the specified parameter needs t > 0 and a positive semidefinite remainder")
        index = 1
        if nullity > 1:
            basis = kernel_vectors(translated)
            if all(commute(v, w) for i, v in enumerate(basis) for w in basis[:i]):
                index = nullity
        nu = eigenvalue_bracket(translated, index, bits)[0]
        beta = material_floor*nu/(t+nu)
        lo = t*(1+sqrt_interval(1+beta/t)[0])/2
        if best is None or lo > best[0]:
            best = (lo, t, nu, index)
        moment_lo = (t+beta+sqrt_interval((t-beta)**2+t*beta)[0])/2
        if best_moment is None or moment_lo > best_moment[0]:
            best_moment = (moment_lo, t)
    lo, t, nu, dimension = best
    moment_lo, moment_t = best_moment
    hill = 5/np.trace(D @ reciprocal)
    return {"pencil_endpoint_enclosure": list(map(str, (rlo, rhi))),
            "test_parameter": str(t), "material_eigenvalue_lower": str(material_floor),
            "soft_subspace_dimension": dimension, "transverse_eigenvalue_lower": str(nu),
            "commutator_bound": str(lo), "moment_commutator_bound": str(moment_lo),
            "moment_test_parameter": str(moment_t),
            "combined_shear_eigenvalue_lower": str(max(lo, moment_lo, hill))}


def evaluate(problem):
    c, s = crystal_matrices(problem)
    bits = problem.get("bits", 64)
    if not isinstance(bits, int) or bits < 1:
        raise ValueError("bits must be a positive integer")
    strain = bound(c, s, Fraction(2), bits, problem.get("stiffness_parameter"))
    stress = bound(s, c, Fraction(1, 2), bits, problem.get("compliance_parameter"))
    lower = Fraction(strain["combined_shear_eigenvalue_lower"])/2
    upper = 1/(2*Fraction(stress["combined_shear_eigenvalue_lower"]))
    return {"shear_modulus_interval": list(map(str, (lower, upper))), "stiffness": strain, "compliance": stress}


def example_crystals():
    axis = np.array([1, 1, -2, 0, 0, 0])
    director = np.array([11, 11, 38, 0, 0, 0])
    soft = np.diag([0, 0, 0, 1, 1, 1])
    base = D-2*J + np.outer(director, director)*Fraction(1, 6)
    return {"repeated": base+10*soft, "simple": base+10*(D-np.outer(axis, axis)*Fraction(1, 6))}


def check_example():
    result = {}
    for name, crystal in example_crystals().items():
        data = evaluate({"stiffness": crystal.tolist(), "stiffness_parameter": 1})
        tested = data["stiffness"]
        dim = 2 if name == "repeated" else 1
        if (tested["pencil_endpoint_enclosure"] != ["1", "1"]
                or tested["soft_subspace_dimension"] != dim or tested["transverse_eigenvalue_lower"] != "10"
                or Fraction(tested["commutator_bound"])/2 <= Fraction("0.5142")
                or Fraction(tested["moment_commutator_bound"])/2 <= Fraction("0.51596")
                or Fraction(data["shear_modulus_interval"][0]) < Fraction(tested["moment_commutator_bound"])/2):
            raise ArithmeticError("commutator example failed")
        result[name] = tested
    return result


if __name__ == "__main__":
    try:
        output = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(output, indent=2))
    except (ValueError, TypeError, KeyError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
