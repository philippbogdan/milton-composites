"""Attained bulk intervals at the sharp Voigt shear for the cyclic crystals in (63)."""

import json
import math
import sys
from decimal import Decimal
from fractions import Fraction

import numpy as np

from axis_texture import sqrt_interval
from energy_bounds import integer_matrix, inverse, positive_integer


NORMAL = (1, 0, 2)  # Held fraction of variant 0, 1, 2 gives normal y, x, z.


def layer(first, second, fraction, held, diagonals, a):
    weights, h = first
    other, g = second
    if weights[held] != other[held]:
        raise ValueError("the chosen normal requires matching fractions at the held index")
    axis = NORMAL[held]

    def normal_entry(w):
        return sum(weight*diagonal[axis] for weight, diagonal in zip(w, diagonals))

    x = normal_entry(weights)+(h-a)/3
    y = normal_entry(other)+(g-a)/3
    mean = tuple((1-fraction)*u+fraction*v for u, v in zip(weights, other))
    axial = x*y/((1-fraction)*y+fraction*x)
    return mean, a+3*(axial-normal_entry(mean))


def prepare(weights, held, leaves, diagonals, a):
    """Two levels preserving uniform deviatoric strain and the given fractions."""
    i, j = [k for k in range(3) if k != held]
    rest = 1-weights[held]
    if not rest:
        return leaves[held]
    first = layer(leaves[held], leaves[i], rest, j, diagonals, a)
    second = layer(leaves[held], leaves[j], rest, i, diagonals, a)
    return layer(first, second, weights[j]/rest, held, diagonals, a)


def cycle_map(leaves, diagonals, a, direction, increment):
    """Bulk after three shear-preserving layers is fractional linear in the initial bulk."""
    def at(bulk):
        node = ((Fraction(1, 3),)*3, 3*bulk)
        for held in (2, 1, 0):
            weights, _ = node
            gain, loss = (held+direction) % 3, (held-direction) % 3
            edge = layer(leaves[held], leaves[gain], 1-weights[held], loss, diagonals, a)
            node = layer(node, edge, increment/weights[loss], held, diagonals, a)
        if node[0] != (Fraction(1, 3),)*3:
            raise ArithmeticError("the cycle did not restore equal fractions")
        return node[1]/3

    # The local harmonic averages are strictly increasing fractional-linear maps.
    # Three exact evaluations recover their composition with a common scale.
    f1, f2, f3 = [at(Fraction(i)) for i in (1, 2, 3)]
    ratio = (f2-f1)/(f3-f2)
    a11 = (1+ratio)*f2-2*f1
    row = [a11, 2*f1-a11, ratio-1, 3-ratio]
    scale = math.lcm(*(v.denominator for v in row))
    entries = [int(v*scale) for v in row]
    divisor = math.gcd(*entries)
    return tuple(v//divisor for v in entries)


def evaluate(problem):
    a, b, u, p = map(Fraction, problem["cyclic"])
    m, q = (a+2*b)/3, (a-b)/3
    data = [m+u, m-2*u-p, m+u+p]
    normal = np.array([[data[0], q-p, q], [q-p, data[1], q+p], [q, q+p, data[2]]], dtype=object)
    if min(a, b) <= 0 or not positive_integer(integer_matrix(normal)[0]):
        raise ValueError("the crystal must be positive definite")
    diagonals = [data[i:]+data[:i] for i in range(3)]
    result = {"hill_bulk_interval": [str(1/np.sum(inverse(normal))), str(a/3)],
              "sharp_maximum_shear": str(b/2)}
    endpoint_data = []
    for f, jump in ((Fraction(1, 3), -p), (Fraction(2, 3), p)):
        af = a-3*f*(1-f)*p*p/(m+u+f*p)
        # Solve for y=af-3k using its smaller root, with a dimensionless radical.
        coeff = af+2*b-jump
        if coeff <= 0:
            raise ArithmeticError("invalid hydrostatic coefficient")
        rad = (1-2*abs(jump)/coeff)*(1+2*abs(jump)/coeff)
        if rad < 0:
            raise ArithmeticError("invalid hydrostatic root")
        roots = [(af-(1-t)*coeff/2)/3 for t in sqrt_interval(rad)]
        # (af-3k)^2-coeff*(af-3k)+jump^2=0.
        polynomial = [af*af-coeff*af+jump*jump, 3*coeff-6*af, Fraction(9)]
        endpoint_data.append({"first_fraction": str(f), "terminal_normal": "x" if f < Fraction(1, 2) else "y",
                              "bulk_polynomial_ascending": list(map(str, polynomial)),
                              "bulk_enclosure": list(map(str, roots))})
    result["attained_endpoints"] = endpoint_data
    leaves = [(tuple(Fraction(i == j) for j in range(3)), a) for i in range(3)]
    w = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    other = list(reversed(w))
    finite = []
    for i, j in ((2, 1), (1, 2)):
        left = prepare(w, i, leaves, diagonals, a)
        right = prepare(other, j, leaves, diagonals, a)
        mean, hydro = layer(left, right, Fraction(1, 2), 1, diagonals, a)
        if any(f != Fraction(1, 3) for f in mean):
            raise ArithmeticError("the endpoint preparation is anisotropic")
        finite.append(hydro/3)
    result["three_level_bulk_interval"] = list(map(str, sorted(finite)))
    start = prepare((Fraction(1, 3),)*3, 0, leaves, diagonals, a)[1]/3
    result["two_level_bulk"] = str(start)
    count = problem.get("cycles")
    if count is not None and (type(count) is not int or count < 0):
        raise ValueError("cycles must be a nonnegative integer")
    cycles = []
    for direction, increment in ((1, Fraction(1, 30)), (-1, Fraction(1, 60))):
        aa, bb, cc, dd = cycle_map(leaves, diagonals, a, direction, increment)
        if min(bb, cc) <= 0 or aa*dd-bb*cc <= 0:
            raise ArithmeticError("invalid bulk transfer matrix")
        disc = Fraction((aa-dd)**2+4*bb*cc)
        fixed = [(aa-dd+v)/(2*cc) for v in sqrt_interval(disc)]
        row = {"direction": direction, "increment": str(increment), "bulk_map": [aa, bb, cc, dd],
               "fixed_bulk_enclosure": list(map(str, fixed))}
        if count is not None:
            transfer = np.array([[aa, bb], [cc, dd]], dtype=object)
            num, den = np.linalg.matrix_power(transfer, count) @ [start.numerator, start.denominator]
            bulk = Fraction(num, den)
            # Decimal formats exact integers even for a long cycle certificate.
            value = str(Decimal(bulk.numerator))
            if bulk.denominator != 1:
                value += "/" + str(Decimal(bulk.denominator))
            row["bulk_after_cycles"] = value
        cycles.append(row)
    result["fixed_shear_cycles"] = cycles
    return result


def check_example():
    result = evaluate({"cyclic": [1, 1, 0, "1/2"], "cycles": 36})
    if (result["hill_bulk_interval"] != ["1/18", "1/3"] or result["sharp_maximum_shear"] != "1/2"
            or result["three_level_bulk_interval"] != ["58166/225789", "176018/678651"]):
        raise ArithmeticError("cyclic example failed")
    for row, expected in zip(result["attained_endpoints"], ((-53, 138, 252), (-17, 30, 144))):
        polynomial = list(map(Fraction, row["bulk_polynomial_ascending"]))
        if any(v/polynomial[-1] != Fraction(w, expected[-1]) for v, w in zip(polynomial, expected)):
            raise ArithmeticError("wrong endpoint polynomial")
        lo, hi = map(Fraction, row["bulk_enclosure"])
        z, ell, q = polynomial
        if not (z+lo*(ell+q*lo) <= 0 <= z+hi*(ell+q*hi)):
            raise ArithmeticError("incorrect bulk enclosure")
    lower, upper = result["fixed_shear_cycles"]
    if (result["two_level_bulk"] != "83/321"
            or lower["bulk_map"] != [310521504, 9909989, 82888416, 328289856]
            or upper["bulk_map"] != [23594581110, 1002214925, 4799661948, 26195033490]
            or Fraction(lower.pop("bulk_after_cycles")) >= Fraction("0.25483")
            or Fraction(upper.pop("bulk_after_cycles")) <= Fraction("0.26032")):
        raise ArithmeticError("finite cyclic laminate certificate failed")
    result["bulk_interval_verified_at_110_levels"] = ["0.25483", "0.26032"]
    return result


if __name__ == "__main__":
    try:
        output = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(output, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
