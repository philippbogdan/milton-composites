"""Rational weak-anisotropy and finite-contrast bounds for cubic polycrystals."""

import json
import sys
from fractions import Fraction


def order_two(a, x):
    return 4/(7*x) + 3/(7*(a+2*x))


def prepared_111_upper(a, d, o):
    """Upper enclosure for the positive twice-shear root in (161), also for rational inputs."""
    hard = max(d, o)
    soft = min(o, 3*d*o/(o+2*d))
    left, right = soft, min(4*soft, hard)
    for _ in range(64):
        x = (left+right)/2
        if x == left or x == right:
            break
        drift = (2*(hard-x)*(soft+2*x)/(2*hard+soft) + 3*(soft-x)
                 - (2/(2*hard+soft)+2/(a+2*soft))*(soft-x)**2)
        if drift > 0:
            left = x
        else:
            right = x
    return right


def eigenvalue_bounds(a, d, o):
    """Bound twice the global minimum shear by (37) and the soft-shear preparation (161)."""
    c, large = min(d, o), max(d, o)
    gap = large-c
    rank = 2 if d >= o else 3
    g_low = max(16/(35*c) + 36/(35*(a+2*c)),
                1/(2*c) + 6/(7*(a+2*c)), order_two(a, c))
    g_high = max(order_two(a, large), 1/(2*large) + 3/(4*(a+2*large)))
    # Positive increments over c avoid subtracting comparable large moduli.
    lower = c + rank*gap/(5 + (5-rank)*gap*g_low)
    upper = c + rank*gap*(1-gap*g_high)/(5 - rank*gap*g_high)
    return lower, min(upper, prepared_111_upper(a, d, o))


def texture_shear_polynomials(a, d, o):
    """The interval between the positive roots, divided by two, is attainable at the given fractions."""
    projections = {"100": (2/(a+2*d), 2/o),
                   "111": (4/(2*d+o), 2/(2*d+o)+2/(a+2*o))}
    polynomials = {}
    for direction, (diagonal, off_diagonal) in projections.items():
        constant = 2*d+3*o-diagonal*d**2-off_diagonal*o**2
        linear = 2*(diagonal*d+off_diagonal*o)-5
        polynomials[direction] = {"constant": str(constant), "linear": str(linear),
                                  "quadratic": str(-diagonal-off_diagonal)}
    return polynomials


def evaluate(problem):
    a, d, o = map(Fraction, problem["cubic"])
    if min(a, d, o) <= 0:
        raise ValueError("the three cubic stiffness eigenvalues must be positive")
    p = (2*d+3*o)/5
    lower, upper = eigenvalue_bounds(a, d, o)
    result = {"bulk": str(a/3), "minimum_shear_bracket": [str(lower/2), str(upper/2)],
              "attainable_shear_interval": [str(upper/2), str(p/2)],
              "bounded_depth_laminate_attains_voigt_shear": d == o,
              "minimum_orientations_for_isotropic_arithmetic_mean": 1 if d == o else 4,
              "orientation_count_lower_bound_at_voigt_shear": 1 if d == o else 5,
              "minimum_squared_distance_at_exact_trace_in_finite_laminates": str(Fraction(7, 10)*(d-o)**2)}
    if a >= 4*p:
        coefficient = Fraction(6, 25)*order_two(a, p)
        estimate = p - coefficient*(d-o)**2
        result.update(sharp_quadratic_coefficient_for_twice_shear=str(coefficient),
                      minimum_shear_quadratic_estimate=str(estimate/2),
                      certified_absolute_error_in_shear=str(max(upper-estimate, estimate-lower)/2))
    if "texture" in problem:
        if problem["texture"] == "four_tetrahedral_frames":
            name = "four_frame_texture"
            factor = Fraction(9, 2500)
        elif problem["texture"] == "five_icosahedral_frames":
            name = "five_frame_texture"
            factor = Fraction(3, 500)
        else:
            raise ValueError("texture must be four_tetrahedral_frames or five_icosahedral_frames")
        large = max(d, o)
        gap = factor*(d-o)**2*(4/large+9/(a+2*large))
        return {"unrestricted": result,
                name: {"bulk": str(a/3), "voigt_shear_gap_lower": str(gap),
                       "maximum_shear_upper": str(p/2-gap),
                       "included_interval_endpoint_polynomials_for_twice_shear":
                           texture_shear_polynomials(a, d, o)}}
    return result


def check_frame_symbol():
    """Verify (147) and (156) on all coefficients of the direction and the quartic."""
    import itertools
    import sympy as sp

    xyz = sp.symbols("x y z")
    phi = (1+sp.sqrt(5))/2
    cycles = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
    basis = [sum(x**4 for x in xyz)-3*sum(x*x for x in xyz)**2/5]
    for i, j, k in cycles:
        a, b, c = xyz[i], xyz[j], xyz[k]
        basis.append(a*b*(-phi**2*a*a+b*b+3*phi*c*c))

    def inner(f, g, degree):
        p, q = sp.Poly(f, *xyz), sp.Poly(g, *xyz)
        return sum(v*q.coeff_monomial(indices)*sp.prod(sp.factorial(k) for k in indices)
                   for indices, v in p.terms())/sp.factorial(degree)

    axes = [sp.eye(3).col(i) for i in range(3)]
    directions = axes+[u+v for u, v in itertools.combinations(axes, 2)]
    pairs = list(itertools.combinations_with_replacement(range(4), 2))
    gram = {(i, j): inner(basis[i], basis[j], 4) for i, j in pairs}
    for n in directions:
        cubics = [sum(n[i]*sp.diff(f, xyz[i]) for i in range(3))/4 for f in basis]
        images = [n/sp.sqrt(10)]
        for i, j, _ in cycles:
            images.append(-(n[j]*axes[i]+phi**2*n[i]*axes[j])/(2*sp.sqrt(2)))
        for i, j in pairs:
            diff = inner(cubics[i], cubics[j], 3)-n.dot(n)*gram[i, j]/4-images[i].dot(images[j])
            if sp.simplify(diff) != 0:
                raise ArithmeticError("five-frame tensor contraction identity failed")

    root = sp.sqrt(13)
    basis = [xyz[i]*xyz[j]*((1+root)*xyz[i]**2+(1-root)*xyz[j]**2-6*xyz[k]**2)
             for i, j, k in cycles]
    for n in directions:
        cubics = [sum(n[i]*sp.diff(f, xyz[i]) for i in range(3))/4 for f in basis]
        for left, right in itertools.combinations_with_replacement(range(3), 2):
            i, j, k = cycles[left]
            expected = ((17+root)*n[i]**2+(17-root)*n[j]**2+6*n[k]**2)/4 if left == right else 0
            if sp.simplify(inner(cubics[left], cubics[right], 3)-expected) != 0:
                raise ArithmeticError("four-frame tensor contraction identity failed")
    # The degree-four pure-frame coefficients use the two cyclic sums of u^3 v.
    u, v, w = xyz
    cyclic = u**3*v+v**3*w+w**3*u
    reverse = u*v**3+v*w**3+w*u**3
    diff = (u-v)*(u-w)*(v-w)*(u+v+w)
    if sp.expand(cyclic-reverse-diff) != 0:
        raise ArithmeticError("cyclic cubic-frame coefficient failed")


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            check_frame_symbol()
            answer = evaluate({"cubic": [5, "53/50", "24/25"]})
            if answer["minimum_shear_bracket"] != ["62842/125875", "1072667/2148500"]:
                raise ArithmeticError("cubic contrast example failed")
            five = evaluate({"cubic": [1, 1, "1/2"], "texture": "five_icosahedral_frames"})
            if (five["five_frame_texture"]["maximum_shear_upper"] != "679/2000"
                    or five["unrestricted"]["minimum_squared_distance_at_exact_trace_in_finite_laminates"] != "7/40"):
                raise ArithmeticError("finite-depth cubic face or five-frame gap failed")
            four = evaluate({"cubic": [1, 1, "1/2"], "texture": "four_tetrahedral_frames"})
            if (four["four_frame_texture"]["maximum_shear_upper"] != "3437/10000"
                    or four["four_frame_texture"]["voigt_shear_gap_lower"] != "63/10000"):
                raise ArithmeticError("four-frame shear gap failed")
            polynomials = four["four_frame_texture"]["included_interval_endpoint_polynomials_for_twice_shear"]
            if polynomials != {"100": {"constant": "11/6", "linear": "1/3", "quadratic": "-14/3"},
                               "111": {"constant": "29/20", "linear": "0", "quadratic": "-17/5"}}:
                raise ArithmeticError("fixed-fraction attainable shear interval failed")
            for a, d, o in ((1, Fraction(1, 10**6), 1), (2, 1, Fraction(1, 10**6))):
                lo, hi = eigenvalue_bounds(Fraction(a), Fraction(d), Fraction(o))
                if not min(d, o) <= lo <= hi < 4*min(o, 3*d*o/(o+2*d)):
                    raise ArithmeticError("high-contrast cubic bound failed")
        else:
            answer = evaluate(json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
