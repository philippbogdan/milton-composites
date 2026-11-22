"""Finite shear enclosures at prescribed bulk, with inner intervals for the two rays (109)."""

import json
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product

import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, TRACE, anisotropy, traces, voigt_variance_deficit
from rank_one_sides import AXES, layer, swap
from translation_gap import eigenvalue_bracket
from weak_dimension import at_bulk, attained_pair, compact_interval


X, Y, Z = AXES
A, B = sp.Rational(3, 5), sp.Rational(4, 5)


def example_marker():
    f = sp.zeros(6)
    for i, j, value in ((0, 5, A), (0, 4, B), (1, 3, 1)):
        f[i, j] = f[j, i] = value
    return f


def invariants(f):
    b, h = traces(f)
    norm = sp.trace(f*f)
    return (sp.expand(b.dot(h)+3*h.dot(h)/4),
            sp.expand(norm-2*b.dot(b)-h.dot(h)-4*b.dot(h)/3))


def shear_deficit(material, eigenvalues, voigt, k):
    """Return the mean shear eigenvalue and a lower bound on five times its deficit."""
    a, b, f = anisotropy(material)
    if f.is_zero_matrix:
        return b, sp.S.Zero
    lower, upper = eigenvalues
    bulk_deficit = a-(3*k if voigt else 1/(3*k))
    hydro, h = traces(f)
    factor, s_squared = (1/sp.sqrt(8), 5) if voigt else (1, sp.Rational(7, 2))
    difference = sp.sqrt(lower*bulk_deficit)-factor*h.norm()
    projection_bound = sp.Max(0, difference)**2/(s_squared*upper)
    qv, qr = invariants(f)
    q, constant = (qv, 7) if voigt else (qr, 16)
    invariant_bound = q*q/(48*constant**2*upper*sp.trace(f*f))
    variance_bound = voigt_variance_deficit(sp.trace(f*f), hydro, h, upper) if voigt else 0
    return b, sp.Max(projection_bound, invariant_bound, variance_bound)


def outer_slice(c, s, spectra, k):
    b, dc = shear_deficit(c, spectra[0], True, k)
    d, ds = shear_deficit(s, spectra[1], False, k)
    return compact_interval(1/(2*(d-ds/5)), (b-dc/5)/2, False)


def half_turn(material, axis):
    signs = [-1, -1, -1]
    signs[axis] = 1
    x, y, z = signs
    rotation = sp.diag(1, 1, 1, y*z, z*x, x*y)
    return rotation*material*rotation


def endpoint_pairs(c, k, voigt, inverse_side):
    rows = []
    xy = (X.cross(A*Y+B*Z), X) if voigt else (X, Y)
    yx = (Y.cross(A*X+Z), Y) if voigt else (Y, X)
    for axes, normals in (((0, 1), xy), ((1, 0), yx)):
        material = c
        for axis, normal in zip(axes, normals):
            material = layer(material, half_turn(material, axis), sp.Rational(1, 2), normal)
        if inverse_side:
            for i, j, fraction in ((0, 2, sp.Rational(1, 3)), (1, 2, sp.Rational(1, 2))):
                normal = AXES[3-i-j] if voigt else AXES[i]+AXES[j]
                material = layer(material, swap(material, i, j), fraction, normal)
        if not (material*TRACE-3*k*TRACE).applyfunc(sp.simplify).is_zero_matrix:
            raise ArithmeticError("endpoint preparation missed the exact Hill bulk")
        for normal in (X, Y+Z):
            shear = attained_pair(material, normal)[1]
            rows.append(((k, k), shear))
    return rows


def certified_slice(c, s, spectra, pairs, k):
    values = [p[1] for p in pairs if p[0] == (k, k)]
    if not values:
        for host, core in product(pairs, repeat=2):
            value = at_bulk(host, core, k)
            if value is not None:
                values.append(value)
    result = {"bulk": str(k), "outer_shear_interval": outer_slice(c, s, spectra, k)}
    if values:
        inner = compact_interval(min(v[1] for v in values), max(v[0] for v in values), True)
        if inner is not None:
            result["attained_shear_interval"] = inner
    return result


def evaluate(problem):
    if "stiffness" in problem:
        raw_c, raw_s = crystal_matrices(problem)
        c, s = (sp.Matrix(m.tolist()) for m in (raw_c, raw_s))
        k = sp.Rational(Fraction(problem["bulk"]))
        if not 1/TRACE.dot(s*TRACE) <= k <= TRACE.dot(c*TRACE)/9:
            return {"excluded_by": "Hill bulk interval"}
        spectra = [(sp.Rational(eigenvalue_bracket(m, 0, 72)[0]),
                    sp.Rational(eigenvalue_bracket(m, 5, 72)[1])) for m in (raw_c, raw_s)]
        return {"bulk": str(k), "outer_shear_interval": outer_slice(c, s, spectra, k)}

    z = sp.Rational(Fraction(problem["contrast"]))
    prescription = problem["prescription"]
    if abs(z) >= 1 or prescription not in ("stiffness", "compliance"):
        raise ValueError("specify stiffness or compliance and a contrast of absolute value below one")
    direct = sp.eye(6)+z*example_marker()
    direct_spectrum = (1-abs(z), 1+abs(z))
    inverse_spectrum = (1/direct_spectrum[1], 1/direct_spectrum[0])
    direct_stiffness = prescription == "stiffness"
    if direct_stiffness:
        c, s = direct, direct.inv()
        spectra = direct_spectrum, inverse_spectrum
    else:
        c, s = direct.inv(), direct
        spectra = inverse_spectrum, direct_spectrum

    low, high = 1/TRACE.dot(s*TRACE), TRACE.dot(c*TRACE)/9
    k = sp.Rational(Fraction(problem["bulk"])) if "bulk" in problem else (low+high)/2
    out = {"prescription": prescription, "contrast": str(z),
           "hill_bulk_interval": list(map(str, (low, high))),
           "hill_shear_interval": list(map(str, (5/(2*sp.trace(D*s)), sp.trace(D*c)/10))),
           "joint_corner": ["1/3", "1/2"], "minimum_layer_depth_at_corner": 2 if z else 0}
    if z == 0:
        out["at_requested_bulk"] = ({"bulk": "1/3", "attained_shear_interval": ["1/2", "1/2"]}
                                    if k == high else {"excluded_by": "Hill bulk interval"})
        return out

    pairs = endpoint_pairs(c, high, True, not direct_stiffness)
    pairs.extend(endpoint_pairs(c, low, False, direct_stiffness))
    if not direct_stiffness:
        w = z*z/(1-z*z)
        m = (1+2*w/3)/2-w*w/(5*(3+w))
        pairs.append(((high, high), (m, m)))
    pairs = list(dict.fromkeys(pairs))
    out["reuss_bulk"] = certified_slice(c, s, spectra, pairs, low)
    out["voigt_bulk"] = certified_slice(c, s, spectra, pairs, high)
    if k == low or k == high:
        out["at_requested_bulk"] = out["reuss_bulk" if k == low else "voigt_bulk"]
    elif low < k < high:
        out["at_requested_bulk"] = certified_slice(c, s, spectra, pairs, k)
    else:
        out["at_requested_bulk"] = {"excluded_by": "Hill bulk interval"}
    return out


def check_wave_constants():
    units = []
    for i, j in combinations_with_replacement(range(6), 2):
        m = sp.zeros(6)
        m[i, j] = m[j, i] = 1
        units.append(m)
    constraints = sp.Matrix([[sp.trace(m) for m in units], [TRACE.dot(m*TRACE) for m in units]])
    basis = [sum((c*m for c, m in zip(vector, units)), sp.zeros(6)) for vector in constraints.nullspace()]
    normal = sp.eye(6).col(2)
    compatible = sp.diag(0, 0, 1, 1, 1, 0)
    for projection, extract, expected in (
            (compatible, -sp.sqrt(3)*normal/4, {sp.Rational(7, 8): 1, 5: 2, 0: 3}),
            (sp.eye(6)-compatible, sp.sqrt(3)*(TRACE-normal)/2, {sp.Rational(7, 2): 1, 2: 2, 0: 3})):
        v = sp.Matrix.hstack(*[(projection*m*D).reshape(36, 1) for m in basis])
        u = sp.Matrix.hstack(*[projection*m*TRACE/sp.sqrt(3)-extract*(2*m[0, 1]-m[5, 5]) for m in basis])
        if any(not (u*vec).is_zero_matrix for vec in v.nullspace()):
            raise ArithmeticError("wave extraction missed a null vector")
        columns = list(v.rref()[1])
        v, u = v[:, columns], u[:, columns]
        if (u*(v.T*v).inv()*u.T).eigenvals() != expected:
            raise ArithmeticError("wave constants in (113) failed")


def check_example():
    check_wave_constants()
    f = example_marker()
    z = sp.symbols("z", real=True)
    g = (-z*f+z*z*(f*f-2*sp.eye(6)/3))/(1-z*z)
    qv, qr = invariants(g)
    expected = z**3*(-12*sp.sqrt(2)/25+29*z/150)/(1-z*z)**2
    if sp.factor(qv-expected) != 0 or sp.factor(qr+4*qv/3) != 0:
        raise ArithmeticError("inverted shear invariant identity failed")
    out = {}
    for prescription in ("stiffness", "compliance"):
        row = evaluate({"prescription": prescription, "contrast": "1/2"})
        for side in ("reuss_bulk", "voigt_bulk", "at_requested_bulk"):
            value = row[side]
            lo, hi = map(Fraction, value["attained_shear_interval"])
            outer_lo, outer_hi = map(Fraction, value["outer_shear_interval"])
            if not outer_lo <= lo < hi <= outer_hi:
                raise ArithmeticError("certified slice nesting failed")
        out[prescription] = row
    return out


if __name__ == "__main__":
    try:
        result = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
