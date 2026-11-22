"""Exact all-angle layer tests for an axis-aligned transversely isotropic crystal.

Supply rational Kelvin 'stiffness' and optional positive rational 'bulk' and
'shear' to test a pair in (27) and (F). Alternatively, 'uniaxial': [M,c]
returns enclosures of the unique single-stack pair for the crystal in (186).
An optional 'bulk' in that input returns the direct-layer shear interval.
"""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from axial_shear import axially_symmetric
from energy_bounds import crystal_matrices, rational_lift
from single_stack import isotropic_data, layer_data


T = sp.Symbol("t", real=True)
B = sp.Symbol("b", real=True)


def layer_polynomials(crystal):
    """Rows contain coefficients of the determinant and five cleared layer properties."""
    material = crystal.copy()
    material[3:, 3:] *= 2
    heights, samples = [], []
    for raw in ((1, 0, 0), (2, 0, 1), (1, 0, 1), (0, 0, 1)):
        normal = np.array([Fraction(k) for k in raw], dtype=object)
        norm2 = normal @ normal
        lift = rational_lift(normal)
        determinant = sp.Matrix(lift.T @ material @ lift).det()/norm2**3
        heights.append(sp.Rational(normal[2]**2/norm2))
        samples.append([determinant*v for v in (1, *layer_data(material, normal))])
    vandermonde = sp.Matrix([[h**k for k in range(4)] for h in heights])
    return (vandermonde.inv()*sp.Matrix(samples)).T


def shear_candidates(rows):
    """Eliminate the bulk variable from affine single-stack constraints."""
    relations = []
    restrictions = []
    for c0, h, mixed, cross, planar, dev in rows.T.nullspace():
        linear = h-cross*B-2*planar*B**2
        constant = mixed+(c0+cross)*B+(3*planar+dev)*B**2
        if linear == 0:
            restrictions.append(constant)
        else:
            restrictions.extend(linear*k-constant*l for l, k in relations)
            relations.append((linear, constant))
    polynomial = sp.Poly(sp.gcd_list([sp.expand(p) for p in restrictions] or [0]), B)
    if polynomial.is_zero:
        return None
    while polynomial.eval(0) == 0:
        polynomial = polynomial.exquo(sp.Poly(B, B))
    return polynomial.clear_denoms(convert=True)[1].primitive()[1]


def moment_test(rows):
    """Return one exact probability measure annihilating the supplied cubic rows."""
    independent = rows.T.rref()[1]
    if not independent:
        return [(sp.Integer(0), sp.Integer(1))]
    if len(independent) == 1:
        row = rows.row(independent[0])
        poly = sp.Poly(sum(v*T**i for i, v in enumerate(row)), T)
        return next(([(t, sp.Integer(1))] for t in poly.real_roots() if 0 <= t <= 1), None)

    system, pivots = rows[:, 1:].row_join(-rows[:, :1]).rref()
    if 3 in pivots:
        return None
    free = sorted(set(range(3))-set(pivots))
    moments = [T, T, T]
    for i, j in enumerate(pivots):
        moments[j] = system[i, 3]-sum(system[i, k]*T for k in free)
    x, y, z = moments
    conditions = (x, z, x*z-y**2, 1-x, y-z, (1-x)*(y-z)-(x-y)**2)
    trials = [sp.Integer(0)]
    if free:
        boundaries = {sp.Integer(0), sp.Integer(1)}
        for condition in conditions:
            poly = sp.Poly(condition, T)
            if poly.degree() > 0:
                boundaries.update(t for t in poly.real_roots() if 0 <= t <= 1)
        cuts = sorted(boundaries)
        trials = cuts+[(a+b)/2 for a, b in zip(cuts, cuts[1:])]
    for value in trials:
        if not all(sp.simplify(g.subs(T, value)) >= 0 for g in conditions):
            continue
        m1, m2, m3 = [sp.simplify(m.subs(T, value)) for m in moments]
        variance = sp.simplify(m2-m1**2)
        if variance == 0:
            return [(m1, sp.Integer(1))]
        linear = sp.simplify((m1*m2-m3)/variance)
        constant = sp.simplify(-m2-linear*m1)
        width = sp.sqrt(sp.simplify(linear**2-4*constant))
        low, high = (-linear-width)/2, (-linear+width)/2
        high_weight = sp.simplify((m1-low)/width)
        return [(low, 1-high_weight), (high, high_weight)]
    return None


def witness(rows, determinant):
    measure = moment_test(rows)
    if measure is None:
        return {"attainable": False}
    weights = [w*sum(c*t**i for i, c in enumerate(determinant)) for t, w in measure]
    total = sum(weights)
    return {"attainable": True, "polar_angles": [
        {"axis_cosine_squared": str(sp.simplify(t)), "fraction": str(sp.simplify(w/total))}
        for (t, _), w in zip(measure, weights)]}


def uniaxial_pair(transverse, axial, prescribed_bulk=None):
    if min(transverse, axial) <= 0:
        raise ValueError("uniaxial stiffness eigenvalues must be positive")
    ratio = axial/transverse
    poly = sp.Poly(8*B**3+(4*ratio-6)*B**2-5*ratio*B-ratio, B)
    (low, high) = next(interval for interval, _ in poly.intervals(eps=sp.Rational(1, 2**80))
                       if interval[0] > 0)

    def bulk(b):
        return (transverse/3)*2*b*(2*b-1)/(b+1)

    result = {"single_stack_pair_unique": True, "normalized_shear_polynomial": list(map(str, poly.all_coeffs())),
              "bulk_enclosure": [str(bulk(low)), str(bulk(high))],
              "shear_enclosure": [str(transverse*low/2), str(transverse*high/2)],
              "minimum_number_of_polar_angles": 1 if ratio == 1 else 2}
    amin = (ratio+sp.sqrt(5*ratio**2+4*ratio))/(2*(1+ratio))
    amax = (sp.sqrt(5+4*ratio)-1)/2
    result["direct_bulk_interval"] = [str(transverse*a/3) for a in (amin, amax)]
    if prescribed_bulk is not None:
        a = 3*sp.Rational(prescribed_bulk)/transverse
        if not amin <= a <= amax:
            result["direct_shear_interval_at_bulk"] = []
        elif ratio == 1:
            result["direct_shear_interval_at_bulk"] = [str(transverse/2)]*2
        else:
            gap = 1-ratio
            slope = 2*a/(1+2*a)
            intercept = (gap*a**2-ratio*(2-a-a**2))/(gap*(1-a)*(1+2*a))
            width = sp.sqrt(slope**2+4*intercept)
            left = max(0, intercept/(1-slope), (slope-width)/2)
            right = min(1, (slope+width)/2)
            ends = []
            for mean in (left, right):
                second = intercept+slope*mean
                z = 7*ratio+5*gap*second
                ell = ratio+gap*(2*mean-second)
                q = 8*ratio+gap*(2+2*mean+4*second)
                ends.append(str(sp.simplify(transverse*(ell+sp.sqrt(ell**2+4*q*z))/(4*q))))
            result["direct_shear_interval_at_bulk"] = ends
    return result


def evaluate(problem):
    if "uniaxial" in problem:
        return uniaxial_pair(*map(sp.Rational, problem["uniaxial"]), prescribed_bulk=problem.get("bulk"))
    crystal, _ = crystal_matrices(problem)
    if not axially_symmetric(crystal):
        raise ValueError("expected transverse isotropy about the third coordinate axis")
    rows = layer_polynomials(crystal)
    polynomial = shear_candidates(rows)
    result = {"single_stack_candidate_polynomial_for_twice_shear":
              None if polynomial is None else list(map(str, polynomial.all_coeffs()))}
    if "bulk" in problem or "shear" in problem:
        a, b = 3*sp.Rational(problem["bulk"]), 2*sp.Rational(problem["shear"])
        if min(a, b) <= 0:
            raise ValueError("bulk and shear must be positive")
        den, h, mixed, cross, planar, dev = [rows.row(i) for i in range(6)]
        single = rows[1:, :]-sp.Matrix(isotropic_data(a, b))*den
        direct = (2*planar+(4*cross-den)*a-h*a**2).col_join(
            planar+6*dev+(den-4*cross)*b-(2*h+6*mixed)*b**2)
        result.update(single_stack=witness(single, den), direct_layers=witness(direct, den))
    return result


def check_examples():
    c = np.eye(6, dtype=object)
    c[2, 2] = Fraction(32, 305)
    test = evaluate({"stiffness": c, "bulk": "8/45", "shear": "2/5"})
    unique = uniaxial_pair(sp.Integer(1), sp.Rational(32, 305))
    if unique["shear_enclosure"] != ["2/5", "2/5"] or not test["single_stack"]["attainable"]:
        raise ArithmeticError("unique uniaxial pair failed")
    if not test["direct_layers"]["attainable"] or len(test["single_stack"]["polar_angles"]) != 2:
        raise ArithmeticError("uniaxial orientation representation failed")
    c[2, 2] = Fraction(1, 10)
    axis = evaluate({"stiffness": c, "bulk": "2/15", "shear": "7/26"})
    if axis["single_stack"]["attainable"] or not axis["direct_layers"]["attainable"]:
        raise ArithmeticError("uniaxial direct axis test failed")
    slice_ = uniaxial_pair(sp.Integer(1), sp.Rational(1, 10), sp.Rational(2, 15))
    if slice_["direct_shear_interval_at_bulk"][0] != "7/26":
        raise ArithmeticError("uniaxial exact direct minimum failed")
    return test


if __name__ == "__main__":
    try:
        output = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(output, indent=2))
    except (ArithmeticError, TypeError, ValueError, KeyError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
