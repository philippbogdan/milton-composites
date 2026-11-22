"""Certified shear intervals at and between the sharp bulks along a fixed-shear crystal ray."""

import json
import sys
from fractions import Fraction

import sympy as sp

from axial_shear import root_interval
from hill_shear_slices import D, J, ROOT2, TRACE, kelvin, spatial


AXES = [sp.eye(3).col(i) for i in range(3)]
BASIS = [spatial(sp.eye(6).col(i)) for i in range(6)]


def rotate(material, rotation):
    action = sp.Matrix.hstack(*(kelvin(rotation*e*rotation.T) for e in BASIS))
    return (action*material*action.T).applyfunc(sp.expand)


def swap(material, i, j):
    rotation = sp.eye(3)
    rotation.row_swap(i, j)
    return rotate(material, rotation)


def wave(normal):
    return sp.Matrix.hstack(*(kelvin((normal*e.T+e*normal.T)/2) for e in AXES))


def layer(left, right, fraction, normal):
    jump = (right-left)*wave(normal)
    block = wave(normal).T*(fraction*left+(1-fraction)*right)*wave(normal)
    return ((1-fraction)*left+fraction*right-fraction*(1-fraction)*jump*block.inv()*jump.T
            ).applyfunc(sp.radsimp)


def terminal_shear(material):
    u = wave(AXES[0])
    gamma = u*(u.T*material*u).inv()*u.T
    z = sp.trace(D*(material-material*gamma*material))
    ell = 2*sp.trace(D*gamma*material)-5
    q = sp.trace(D*gamma)
    z, ell, q = map(lambda x: Fraction(sp.radsimp(x)), (z, ell, q))
    lo, hi = root_interval(z, ell, q)
    return {"shear_polynomial_ascending": list(map(str, (z, 2*ell, -4*q))),
            "root_enclosure": list(map(str, (lo/2, hi/2)))}


def endpoint(material, bulk, voigt):
    def normal(i, j):
        return AXES[3-i-j] if voigt else AXES[i]+AXES[j]

    first = layer(material, swap(material, 1, 2), sp.Rational(1, 2), normal(1, 2))
    sister = swap(first, 0, 1)
    second = layer(first, sister, sp.Rational(2, 3), normal(0, 1))
    outer_sister = swap(second, 1, 2)
    tilted = rotate(first, sp.Matrix([[1,0,0],[0,1/ROOT2,-1/ROOT2],[0,1/ROOT2,1/ROOT2]]))
    modified = layer(tilted, sister, sp.Rational(2, 3), normal(0, 1))
    paths = []
    for branch in (second, modified):
        root = layer(branch, outer_sister, sp.Rational(1, 2), normal(1, 2))
        if not (root*TRACE-3*bulk*TRACE).applyfunc(sp.simplify).is_zero_matrix:
            raise ArithmeticError("the stack missed its prescribed Hill bulk")
        paths.append(terminal_shear(root))
    boxes = [list(map(Fraction, p["root_enclosure"])) for p in paths]
    inner = [min(v[1] for v in boxes), max(v[0] for v in boxes)]
    out = {"bulk": str(bulk), "unrotated_and_rotated_paths": paths}
    if inner[0] <= inner[1]:
        out["attained_inner_shear_interval"] = list(map(str, inner))
    return out


def interpolate(host, core, host_shear, core_shear, target):
    delta = core-host
    affine_fraction = (target-host)/delta
    shift = 4*host_shear/3
    f = affine_fraction*(core+shift)/(host+shift+affine_fraction*delta)
    p, q = 3*host, 2*host_shear
    d = Fraction(2, 5)*(1/q+1/(p+2*q))
    diff = 2*(core_shear-host_shear)
    return host_shear+f*diff/(2*(1+(1-f)*d*diff))


def evaluate(problem):
    b0 = sp.Rational(Fraction(problem["b"]))
    values = list(map(lambda v: sp.Rational(Fraction(v)), problem["director_eigenvalues"]))
    if len(values) != 3 or b0 <= 0:
        raise ValueError("expected three director eigenvalues and positive b")
    if sum(values) < 0:
        values = [-v for v in values]
    values.sort()
    if sum(values)**2/2-sum(v*v for v in values) <= b0 or values[0] == values[-1]:
        raise ValueError("the base crystal needs positive stiffness and varying bulk")
    x, y, v = values if values[1] != values[2] else (values[1], values[0], values[2])
    s, t = (x+y+v)/3, (y+v)/2
    g = sum((val-s)**2 for val in values)/5
    a, b = 3*s*s-2*b0, b0+g
    l = (x-t)/(3*s)
    gaps = [4*l*(l+1)*(2*l*l+2*l-1)/(1-l)**2, -4*l*(4*l*l+l-2)/(l+2)**2]
    slopes = [sp.factor((s*s+2*g/3)*(y-v)**2*abs(d)/(240*w*w)) for d, w in zip(gaps, (x,t))]
    result = {"voigt_and_reuss_width_coefficients_at_one": list(map(str, slopes)),
              "uniform_width_coefficient_at_zero": str(3*g*g/4*(4/(7*b)+3/(7*(a+2*b))))}
    if "contrast" not in problem:
        return result
    z = sp.Rational(Fraction(problem["contrast"]))
    director = sp.Matrix([x,y,v,0,0,0])
    base = b0*(D-2*J)+director*director.T
    material = (1-z)*(a*J+b*D)+z*base
    if not material.is_positive_definite:
        raise ValueError("contrast gives a crystal outside the positive-definite interval")
    high, low = a/3, 1/TRACE.dot(material.inv()*TRACE)
    result["voigt"] = endpoint(material, high, True)
    result["reuss"] = endpoint(material, low, False)
    if "bulk" in problem:
        k = Fraction(problem["bulk"])
        if not low <= k <= high:
            raise ValueError("bulk is outside the Hill interval at this contrast")
        if k in (low, high):
            side = result["voigt" if k == high else "reuss"]
            result["at_requested_bulk"] = side
        elif all("attained_inner_shear_interval" in result[side] for side in ("voigt","reuss")):
            vr, rr = [list(map(Fraction, result[side]["attained_inner_shear_interval"]))
                      for side in ("voigt","reuss")]
            paths = [interpolate(Fraction(high), Fraction(low), h, c, k) for h in vr for c in rr]
            result["at_requested_bulk"] = {"bulk": str(k), "attained_inner_shear_interval":
                                           list(map(str, (min(paths), max(paths))))}
        else:
            result["at_requested_bulk"] = {"bulk": str(k), "status": "endpoint root enclosures overlap"}
    return result


def check_example():
    data = {"b":1, "director_eigenvalues":[1,1,2], "contrast":"99/100", "bulk":"2/3"}
    result = evaluate(data)
    if result["voigt_and_reuss_width_coefficients_at_one"] != ["637/194400","154/151875"]:
        raise ArithmeticError("moving-side slope example failed")
    for row in ("voigt","reuss","at_requested_bulk"):
        lo, hi = map(Fraction, result[row]["attained_inner_shear_interval"])
        if not lo < hi:
            raise ArithmeticError("finite-contrast interior interval failed")
    return result


if __name__ == "__main__":
    try:
        data = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(data, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
