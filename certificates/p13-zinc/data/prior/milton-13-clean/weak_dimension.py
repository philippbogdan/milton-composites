"""Classify the weak-anisotropy region, with third-order and finite-contrast witnesses."""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from axial_shear import root_interval
from energy_bounds import crystal_matrices
from hill_shear_slices import D, J, TRACE, algebraic_bounds, anisotropy, kelvin, spatial
from rank_one_sides import BASIS, wave
from translation_gap import eigenvalue_bracket


def rational(value):
    return sp.Rational(Fraction(value))


def shear_block(q):
    action = sp.Matrix.hstack(*(kelvin(q*e+e*q) for e in BASIS))
    return (D*action*D).applyfunc(sp.expand)


def read_ray(problem):
    if "stiffness" in problem:
        c, _ = crystal_matrices(problem)
        return anisotropy(sp.Matrix(c.tolist()))
    a, b = map(rational, problem["reference"])
    eig = list(map(rational, problem["director_eigenvalues"]))
    if min(a, b) <= 0 or len(eig) != 3 or sum(eig) != 0:
        raise ValueError("expected a positive reference and three traceless director eigenvalues")
    q = sp.diag(*eig)
    u = kelvin(q)
    return a, b, TRACE*u.T+u*TRACE.T+rational(problem["deviatoric_multiplier"])*shear_block(q)


def wave_values(f, ref, normal):
    lift = wave(normal)
    green = lift*(lift.T*ref*lift).inv()*lift.T
    rows = []
    for projection, rank in ((J,1),(D,5)):
        second = sp.trace(projection*f*green*f)/rank
        first_moment = sp.trace(projection*f*green*f*green*f)/rank
        third = first_moment-2*second*sp.trace(projection*green*f)/rank
        rows.append((sp.factor(second), sp.factor(third)))
    return rows


def enclosed_root(z, ell, q):
    z, ell, q = (sp.expand(sp.radsimp(x)) for x in (z,ell,q))
    if all(x.is_Rational for x in (z,ell,q)):
        return tuple(map(sp.Rational, root_interval(*map(Fraction,(z,ell,q)))))
    # Oblique Kelvin matrices with rational normals commonly lie in Q(sqrt(2)).
    # The positive root increases with z and ell and decreases with q.
    try:
        (zl, zh), (el, eh), (ql, qh) = map(algebraic_bounds, (z, ell, q))
    except (ValueError, TypeError):
        pass
    else:
        if zl > 0 and ql > 0:
            lower = root_interval(zl, el, qh)[0]
            upper = root_interval(zh, eh, ql)[1]
            return sp.Rational(lower), sp.Rational(upper)
    # Other algebraic inputs retain the exact radical enclosure.
    root = (ell+sp.sqrt(ell**2+4*z*q))/(2*q)
    scale = 2**100
    floor = sp.floor(scale*root)
    return floor/scale, sp.ceiling(scale*root)/scale


def attained_pair(material, normal):
    lift = wave(normal)
    green = lift*(lift.T*material*lift).inv()*lift.T
    rows = []
    for projection, rank, divisor in ((J,1,3),(D,5,2)):
        z = sp.trace(projection*(material-material*green*material))
        ell = 2*sp.trace(projection*green*material)-rank
        q = sp.trace(projection*green)
        rows.append(tuple(v/divisor for v in enclosed_root(z,ell,q)))
    return rows


def at_bulk(host, core, k):
    """Enclose the attained shear of (25) at k using certified input root boxes."""
    (hl, hh), (ml, mh) = host
    (cl, ch), (nl, nh) = core
    if hh <= k <= cl and cl > hh:
        increasing = False
    elif ch <= k <= hl and hl > ch:
        increasing = True
    else:
        return None

    def fraction(h, c, m):
        shift = 4*m/3
        return (k-h)*(c+shift)/((c-h)*(k+shift))

    f0, f1 = fraction(hl, cl, ml), fraction(hh, ch, mh)
    fl, fh = (f0, f1) if increasing else (f1, f0)
    if not 0 <= fl <= fh <= 1:
        raise ArithmeticError("invalid bulk interpolation bracket")

    def shear(h, m, n, f):
        d = sp.Rational(2,5)*(1/(2*m)+1/(3*h+4*m))
        return m+f*(n-m)/(1+2*(1-f)*d*(n-m))

    return min(shear(hl,ml,nl,f) for f in (fl,fh)), max(shear(hh,mh,nh,f) for f in (fl,fh))


def compact_interval(lo, hi, inward):
    """Round an interval to short decimals as rationals, keeping the requested inclusion."""
    if lo > hi:
        return None
    for places in (12, 20, 32):
        scale = 10**places
        lower = (sp.ceiling if inward else sp.floor)(lo*scale)/scale
        upper = (sp.floor if inward else sp.ceiling)(hi*scale)/scale
        if lower <= upper and (lo == hi or lower < upper):
            return [str(lower), str(upper)]
    return [str(lo), str(hi)]


def finite_slice(ref, f, b, z, normals, x, alpha, beta):
    material = ref+z*f
    if not material.is_positive_definite:
        raise ValueError("contrast produces a crystal outside the positive-definite interval")
    a = TRACE.dot(ref*TRACE)/3
    k = (a-z*z*x)/3
    if not 1/TRACE.dot(material.inv()*TRACE) <= k <= a/3:
        return {"excluded_by":"Hill bulk interval"}
    relative = np.array([[Fraction(v) for v in row] for row in (ref.inv()*material).tolist()],
                        dtype=object)
    lo = max(sp.Rational(eigenvalue_bracket(relative,0,64)[0]),
             1/max(sum(abs(v) for v in row) for row in (material.inv()*ref).tolist()))
    hi = sp.Rational(eigenvalue_bracket(relative,5,64)[1])
    xcap = (f*TRACE).dot(f*TRACE)/3
    ylo = (beta+alpha*lo*x)/hi
    yhi = (beta+alpha*min(hi*x, xcap))/lo
    ml = max(5/(2*sp.trace(D*material.inv())), (1-z*z*yhi)/2)
    mh = min(sp.Rational(1,2), (1-z*z*ylo)/2)
    out = {"physical_bulk":str(b*k), "outer_physical_shear_interval":compact_interval(b*ml,b*mh,False)}
    pairs = [attained_pair(material,n) for n in normals]
    paths = [iv for p in pairs for q in pairs if (iv:=at_bulk(p,q,k)) is not None]
    paths += [p[1] for p in pairs if p[0][0] == p[0][1] == k]
    if paths:
        inner = compact_interval(b*min(v[1] for v in paths), b*max(v[0] for v in paths), True)
        if inner is not None:
            out["attained_physical_shear_interval"] = inner
    return out


def evaluate(problem):
    a, b, f = read_ray(problem)
    if f.is_zero_matrix:
        return {"shape":"point", "physical_bulk":str(a/3), "physical_shear":str(b/2)}
    r, f = a/b, f/b
    q = spatial(f*TRACE)/3
    if q.is_zero_matrix:
        return {"shape":"vertical interval", "physical_bulk":str(a/3), "shear_width_power":2}
    block = (D*f*D).applyfunc(sp.expand)
    lift = shear_block(q)
    t = sp.radsimp(sp.trace(block*lift)/sp.trace(lift*lift))
    if not (block-t*lift).applyfunc(sp.expand).is_zero_matrix:
        return {"second_order_shape":"positive area", "area_power":4, "closed_bulk_shear_width_power":2,
                "hill_bulk_shear_width_powers":{"voigt":2, "reuss":2}}
    pv = (2*t-3)**2*(2*(r+1)*t+3)/(3*(r+2)**2)
    pr = -(t+3)**3/(6*(r+2)**2)
    q2, q3 = sp.trace(q*q), sp.trace(q**3)
    amplitude = sp.sqrt(q2**3/12+q3**2)
    cv, cr = [sp.radsimp(b*amplitude*abs(v)/120) for v in (pv,pr)]
    if t == sp.Rational(3,2):
        cv = sp.radsimp(3*b*q2**sp.Rational(3,2)/(320*sp.sqrt(6)))
    if t == -3/(2*(r+1)):
        tau = sp.sqrt(q2)/(4*sp.sqrt(6))
        cv = sp.radsimp(27*b*tau**3/(80*(r+1)**3))
    sides = {"hill_bulk_shear_width_powers":{"voigt":3, "reuss":4 if t == -3 else 3},
             "voigt_and_reuss_cubic_width_lower_coefficients":[str(cv),str(cr)]}
    if t == -3:
        sides["reuss_quartic_width_lower_coefficient"] = str(27*b*q2**2*(4+3/(r+2))/700)
        sides["reuss_shear_eigenvalue_over_b_through_cubic"] = list(map(str,(
            1, 0, -21*q2/10, 9*q3/5)))
    if t == 0:
        t, alpha = 0, 0
    elif t == 12/(r+4):
        t, alpha = 12/(r+4), 32/(5*(r+4)**2)
    else:
        return dict(sides, second_order_shape="positive area", area_power=4, interior_shear_width_power=2)
    beta = sp.factor(q.norm()**2*((3-2*t)**2/(3*(r+2))+t*t)/5)
    out = dict(sides, second_order_shape="inclined segment" if t else "horizontal segment",
               area_power=5, closed_bulk_shear_width_power=3, slope_and_intercept=list(map(str,(alpha,beta))))
    default = [[1,0,0],[0,1,0],[0,0,1],[1,0,1],[2,0,1],[1,1,1],[1,0,2]]
    normals = [sp.Matrix(list(map(rational, n))) for n in problem.get("normals",default)]
    if not normals or any(n.shape != (3,1) or n.is_zero_matrix for n in normals):
        raise ValueError("expected nonzero three-component normals")
    ref = r*J+D
    points = []
    for n in normals:
        (x,cj), (_,cd) = wave_values(f,ref,n)
        points.append([x, sp.factor(cd-alpha*cj)])
    out["attained_limiting_points_X_Z"] = [list(map(str,v)) for v in points]
    if "normalized_bulk" in problem or "contrast" in problem:
        z, x = rational(problem["contrast"]), rational(problem["normalized_bulk"])
        if z == 0:
            raise ValueError("a nonzero contrast is required for a normalized bulk")
        out["at_contrast"] = finite_slice(ref,f,b,z,normals,x,alpha,beta)
    return out


def check_example():
    result = {}
    for r, t, powers in ((1,-3,[3,4]), (1,"-3/4",[3,3]), (4,"3/2",[3,3])):
        row = evaluate({"reference":[r,1], "director_eigenvalues":[-1,-1,2],
                        "deviatoric_multiplier":t})
        if list(row["hill_bulk_shear_width_powers"].values()) != powers:
            raise ArithmeticError("sharp Hill-side order failed")
        if sp.sympify(row["voigt_and_reuss_cubic_width_lower_coefficients"][0]) <= 0:
            raise ArithmeticError("missing positive Voigt-side coefficient")
        if t == -3 and row["reuss_shear_eigenvalue_over_b_through_cubic"] != ["1","0","-63/5","54/5"]:
            raise ArithmeticError("Reuss-side cubic expansion failed")
    for t in (0,"12/5"):
        data = {"reference":[1,1], "director_eigenvalues":[-1,-1,2],
                "deviatoric_multiplier":t, "contrast":"1/100", "normalized_bulk":10}
        row = evaluate(data)
        iv = list(map(rational,row["at_contrast"]["attained_physical_shear_interval"]))
        outer = list(map(rational,row["at_contrast"]["outer_physical_shear_interval"]))
        if row["area_power"] != 5 or not outer[0] <= iv[0] < iv[1] <= outer[1]:
            raise ArithmeticError("third-order finite-contrast example failed")
        result[str(t)] = row["at_contrast"]
    # These four traceless matrices give independent evaluations on the four
    # cubic invariants of Q and a unit normal. Keep r symbolic throughout.
    r = sp.symbols("r", positive=True)
    a = -288*(r*r+13*r+4)/(5*(r+2)*(r+4)**3)
    b = 72*(2*r**3+37*r*r+88*r+80)/(5*(r+2)**2*(r+4)**3)
    c = 96*(r+2)/(5*(r+4)**3)
    matrices = [sp.diag(-1,0,1), sp.diag(-1,-1,2), sp.Matrix([[0,0,1],[0,-1,0],[1,0,1]]),
                sp.Matrix([[1,0,2],[0,1,0],[2,0,-2]])]
    invariants = []
    for q in matrices:
        h, u = q[2,2], (q*q)[2,2]
        invariants.append([h**3,h*u,sp.trace(q*q)*h,sp.trace(q**3)])
        v = kelvin(q)
        f = TRACE*v.T+v*TRACE.T+12/(r+4)*shear_block(q)
        (_,cj), (_,cd) = wave_values(f,r*J+D,sp.Matrix([0,0,1]))
        expected = a*h*u+b*sp.trace(q*q)*h+c*sp.trace(q**3)
        if sp.factor(cd-32*cj/(5*(r+4)**2)-expected) != 0:
            raise ArithmeticError("symbolic inclined cubic formula failed")
    if sp.Matrix(invariants).det() == 0:
        raise ArithmeticError("dependent cubic verification points")
    return result


if __name__ == "__main__":
    try:
        data = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(data, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
