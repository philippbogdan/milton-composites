"""Rational shear enclosures, including an attainable fixed-bulk interval in (208)."""

import json
import sys
from fractions import Fraction

from axis_texture import sqrt_interval
from weak_region import halfplane_vertices, wave_vertices


def feasible_weights(rows):
    """Clip the simplex in (w0,w1), using w2=1-w0-w1."""
    halfplanes = [(-1, 0, 0), (0, -1, 0), (1, 1, 1)]
    for (v0, v1, v2), lo, hi in rows:
        a, b = v0-v2, v1-v2
        halfplanes.extend([(a, b, hi-v2), (-a, -b, v2-lo)])
    return [(p, q, 1-p-q) for p, q in halfplane_vertices(halfplanes)]


def triangle_slice(a, b, s, t, fraction, lower, upper, energies):
    """Certify the normalized triangle approximation with the physical bulk held exact."""
    d = b+2*t
    determinant = a*d-18*s*s
    x = [2*b/(a+2*b), Fraction(1), Fraction(0)]
    y = [value/t**2 for value in energies]
    values = [sum(w*q for w, q in zip(weights,y))
              for weights in feasible_weights([(x,fraction,fraction)])]
    beta = max(abs(f-1) for f in (d/(b*upper),d/(b*lower),lower*b/d,upper*b*a/determinant))
    y_error = max(y)*max(abs(1/upper-1),abs(1/lower-1))
    contrast = upper*max(a,b)/(lower*min(a,b))
    inner_error = y_error+contrast**2*(max(y)/lower-min(y)/upper)*beta/(1+beta)
    outer_error = y_error+(max(y)-min(y))*min(1,beta)
    low, high = (b-t*t*(max(values)-inner_error))/2, (b-t*t*(min(values)+inner_error))/2
    return {"triangle_normalized_shear_deficit_interval": list(map(str,(min(values),max(values)))),
            "triangle_to_attainable_error": str(inner_error), "attainable_to_triangle_error": str(outer_error),
            "included_physical_shear_interval": [str(low),str(high)] if low <= high else []}


def evaluate(problem):
    a, b, s, t = map(Fraction, problem["axial"])
    d, plane, mixed = b+2*t, b-2*t, b+t
    coupling = 18*s*s
    det = a*d-coupling
    if min(a, b, plane, mixed, det) <= 0:
        raise ValueError("the reference and crystal must be positive definite")
    ratio = d/b
    disc = (1-ratio)**2+4*coupling/(a*b)
    hard = (1+ratio+sqrt_interval(disc)[1])/2
    hi = max(hard, plane/b, mixed/b)
    lo = min(det/(a*b*hard), plane/b, mixed/b)
    hydro_compliance = d/det
    shear_compliance = (a/det+2/plane+2/mixed)/5
    x, y = zip(*[(6*p, 6*q) for p, q in wave_vertices(a, b, s, t)])
    z = [coupling*value/(det*det) for value in (a*b/(a+2*b), 0, b)]
    bulk_range = [1/(3*hydro_compliance), a/3]
    shear_range = [1/(2*shear_compliance), b/2]

    def hydro_rows(k):
        deficit = a-3*k
        reciprocal_deficit = hydro_compliance-1/(3*k)
        return [(x, lo*deficit, hi*deficit),
                (z, reciprocal_deficit/hi, reciprocal_deficit/lo)]

    def shear_enclosure(k):
        energies = [sum(v*w for v, w in zip(y, weights))
                    for weights in feasible_weights(hydro_rows(k))]
        return list(map(str, (max(shear_range[0], (b-max(energies)/lo)/2),
                              min(shear_range[1], (b-min(energies)/hi)/2))))

    result = {"bulk_interval": list(map(str, bulk_range)),
              "relative_stiffness_bounds": list(map(str, (lo, hi))),
              "shear_enclosure_at_reuss_bulk": shear_enclosure(bulk_range[0]),
              "shear_enclosure_at_voigt_bulk": shear_enclosure(bulk_range[1])}
    if "bulk" in problem or "fraction_from_voigt" in problem:
        if "fraction_from_voigt" in problem:
            fraction = Fraction(problem["fraction_from_voigt"])
            if not 0 <= fraction <= 1:
                raise ValueError("fraction_from_voigt must be in [0,1]")
            k = bulk_range[1]-fraction*(bulk_range[1]-bulk_range[0])
            if "bulk" in problem and k != Fraction(problem["bulk"]):
                raise ValueError("bulk and fraction_from_voigt specify different bulks")
        else:
            k = Fraction(problem["bulk"])
        if not bulk_range[0] <= k <= bulk_range[1]:
            raise ValueError("requested bulk outside the Hill interval")
        result["prescribed_bulk"] = str(k)
        result["shear_enclosure_at_bulk"] = shear_enclosure(k)
        if s and t:
            fraction = (bulk_range[1]-k)/(bulk_range[1]-bulk_range[0])
            result["resolved_triangle"] = triangle_slice(a,b,s,t,fraction,lo,hi,y)
    if "pair" in problem:
        k, m = map(Fraction, problem["pair"])
        weights = []
        if bulk_range[0] <= k <= bulk_range[1] and shear_range[0] <= m <= shear_range[1]:
            shear_deficit = b-2*m
            weights = feasible_weights(hydro_rows(k) + [(y, lo*shear_deficit, hi*shear_deficit)])
        result["pair_test"] = "passes_wave_test" if weights else "excluded"
        result["wave_weight_vertices"] = [list(map(str, row)) for row in weights]
    return result


def check_example():
    data = {"axial": [1, 1, "1/15", "1/10"]}
    result = evaluate(data)
    if (result["bulk_interval"] != ["14/45", "1/3"]
            or result["shear_enclosure_at_reuss_bulk"] != ["387/800", "687/1400"]
            or result["shear_enclosure_at_voigt_bulk"] != ["197/400", "347/700"]):
        raise ArithmeticError("wrong endpoint enclosures")
    for k, m, vertex in (("1/3", "247/500", [0, 0, 1]), ("14/45", "487/1000", [0, 1, 0])):
        answer = evaluate(dict(data, pair=[k, m]))
        if answer["wave_weight_vertices"] != [list(map(str, vertex))]:
            raise ArithmeticError("an incorrect angular order survived")
    for k in result["bulk_interval"]:
        if evaluate(dict(data, pair=[k, "491/1000"]))["pair_test"] != "excluded":
            raise ArithmeticError("the endpoint gap was not detected")
    narrow = evaluate({"axial":[1,1,"1/10000","1/50"],"fraction_from_voigt":"2/3"})
    if (Fraction(narrow["shear_enclosure_at_reuss_bulk"][0])-Fraction(narrow["shear_enclosure_at_voigt_bulk"][1])
            < Fraction(1,90000)):
        raise ArithmeticError("the collapsing bulk sides lost their shear separation")
    included = list(map(Fraction,narrow["resolved_triangle"]["included_physical_shear_interval"]))
    outer = list(map(Fraction,narrow["shear_enclosure_at_bulk"]))
    if len(included)!=2 or not outer[0] <= included[0] < included[1] <= outer[1]:
        raise ArithmeticError("the finite-contrast interior of the resolved triangle failed")
    return result


if __name__ == "__main__":
    try:
        answer = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
