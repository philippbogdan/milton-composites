"""Sharp shear sections and same-texture tests for a strictly certified axial extremum."""

import json
import sys
from fractions import Fraction

import sympy as sp

from axial_crossings import E, MIX, PLANE, V
from hill_shear_slices import D, J, TRACE


def axial_material(constants):
    """Hydrostatic entry, coupling divided by sqrt(2), and the three shear entries."""
    a, h, s0, s1, s2 = (sp.Rational(Fraction(v)) for v in constants)
    if min(a, s1, s2, a*s0-2*h*h) <= 0:
        raise ValueError("the five axial entries must define a positive-definite tensor")
    return a*J+sp.sqrt(2)*h*(E*V.T+V*E.T)+s0*V*V.T+s1*MIX+s2*PLANE


def axial_roots(material, complementary):
    basis = sp.eye(6)[:, [0, 1, 5] if complementary else [2, 3, 4]]
    green = basis*(basis.T*material*basis).inv()*basis.T
    roots = {}
    for name, proj, rank in (("bulk", J, 1), ("shear", D, 5)):
        const = sp.trace(proj*(material-material*green*material))
        linear = 2*sp.trace(proj*green*material)-rank
        q = sp.trace(proj*green)
        disc = sp.sqrt(sp.factor(linear**2+4*q*const))
        beta = sp.factor((linear+disc)/(2*q))
        rate = sp.factor((1+disc/rank)/2)
        roots[name] = (beta, rate)
    beta, _ = roots["shear"]
    wave = green*(beta*sp.eye(6)-material)*D
    return roots, wave, green


def defect_bound(material, projector, root_data, benchmark_rate):
    beta, probe_rate = root_data
    misfit = material-beta*sp.eye(6)
    drive = sp.trace(projector*misfit*material.inv()*misfit)/sp.trace(projector)
    mismatch = (probe_rate-benchmark_rate)**2
    return sp.factor(mismatch*drive/((2*benchmark_rate-1)*probe_rate**2+mismatch))


def physical_value(eigenvalue, factor, complementary):
    return sp.factor((1/eigenvalue if complementary else eigenvalue)/factor)


def bulk_enclosure(alpha, err, complementary, hill):
    gap = sp.sqrt(err*(4*alpha+err))
    # The conjugate expression avoids cancellation at a large error.
    upper = alpha+(err+gap)/2
    lo, hi = (1/(3*upper), upper/(3*alpha**2)) if complementary else (alpha**2/(3*upper), upper/3)
    return max(hill[0], lo), min(hill[1], hi)


def coordinate(value, axial):
    return axial if value == "axial" else sp.Rational(Fraction(value))


def axis_distribution(pairs):
    return [(sp.Rational(Fraction(w)), sp.Matrix([sp.Rational(Fraction(v)) for v in n])) for w, n in pairs]


def degree_two_power(wave):
    # The two degree-two axial directions are orthogonal in the physical Gram metric.
    jordan = 2*V*V.T+MIX-2*PLANE
    return sp.factor(E.dot(wave*V)**2+sp.trace(wave.T*jordan)**2/14)


def hydrostatic_trials(c, d):
    a, coupling, g = E.dot(c*E), E.dot(c*V), V.dot(c*V)
    rho = (d-1)/d
    correction = sp.factor(coupling**2*(1-rho**2)/(a+2*g+2*sp.sqrt(2)*coupling*rho))
    return sp.factor((a*g-coupling**2)/(3*(g-correction))), sp.factor((a-2*correction)/3)


def nearby_section(c, s, complementary, roots, green, power, hill, shear, gaps):
    """Quantitative bulk enclosure from the two physical translation gaps."""
    material = s if complementary else c
    alpha, bulk_rate = roots["bulk"]
    beta, d = roots["shear"]
    b = 1/(2*shear) if complementary else 2*shear
    gm, gw = (sp.Rational(gaps[name]) for name in ("material", "wave"))
    epsilon = (1/sp.sqrt(gm)+1/sp.sqrt(gw))*sp.sqrt(5*(b-beta))
    t0, t2 = epsilon/sp.sqrt(5), epsilon/sp.sqrt(power)
    linear = 2*t0+(d+abs(d-1))*t2
    constant = 2*(1+t0)*(1/d+t2)
    norm = (linear+sp.sqrt(linear**2+4*(2*d-1)*constant))/(2*(2*d-1))
    misfit = material-alpha*sp.eye(6)
    x = E-green*misfit*E
    xnorm = sp.sqrt(sp.factor((x-bulk_rate*E).dot(x-bulk_rate*E)))
    y = material*x-alpha*bulk_rate*E
    ynorm = sp.sqrt(sp.factor(y.dot(y)))
    drive = sp.sqrt(sp.factor((misfit*E).dot(material.inv()*misfit*E)))
    error = (drive*(abs(bulk_rate-d)*norm+t0)
             +(sp.sqrt(sp.trace(material))*xnorm+sp.sqrt(sp.trace(material.inv()))*ynorm)*t2)
    lo, hi = bulk_enclosure(alpha, error**2, complementary, hill)
    signal = (1-t0)/d-t2
    if signal <= 0:
        return lo, hi
    wnorm = d*sp.sqrt(norm**2-((1-t0)/d)**2)+t0

    def trial_upper(test, gamma):
        a, coupling, g = E.dot(test*E), E.dot(test*V), V.dot(test*V)
        leading = a+2*gamma*coupling*(d-1)/d+gamma**2*g
        energy = leading*wnorm**2+gamma**2*g*(2*wnorm*t2+t2**2)+2*abs(gamma*coupling)*t0*wnorm/d
        trial_norm = sp.sqrt(energy)+abs(gamma)*sp.sqrt(sp.trace(test))*t2
        return a-(gamma*coupling*signal/trial_norm)**2
    return max(lo, 1/(3*trial_upper(s, -1/sp.sqrt(2)))), min(hi, trial_upper(c, sp.sqrt(2))/3)


def extremal_section(c, complementary, problem, gaps):
    """The calling shear test has already proved strict complementary null spaces."""
    s = c.inv()
    material = s if complementary else c
    roots, wave, green = axial_roots(material, complementary)
    power = degree_two_power(wave)
    quartic = sp.factor((wave[5, 5]-3*wave[0, 2])/2 if complementary else
                        3*wave[2, 2]/2-2*wave[3, 3])
    alpha, bulk_rate = roots["bulk"]
    beta, rate = roots["shear"]
    k0 = physical_value(alpha, 3, complementary)
    m0 = physical_value(beta, 2, complementary)
    full_transfer = bool(quartic != 0 and 1 <= rate <= sp.Rational(5, 4))
    err = defect_bound(material, J, roots["bulk"], rate)
    matched = sp.simplify(bulk_rate-rate) == 0
    kr, kv = 1/TRACE.dot(s*TRACE), TRACE.dot(c*TRACE)/9
    unique = bool(full_transfer or matched or kr == kv or err == 0)
    out = {"attained_bulk": str(k0), "sharp_shear": str(m0),
           "shear_amplitude": str(rate), "hydrostatic_amplitude": str(bulk_rate),
           "fourth_harmonic_coefficient": str(quartic), "all_axial_reassignments_certified": full_transfer,
           "unique_bulk_certified": unique}
    if kr != kv:
        gm, gw = (sp.Rational(gaps[key]) for key in ("material", "wave"))
        gap = 1/(5*(1/sp.sqrt(gm)+1/sp.sqrt(gw))**2*(1/sp.sqrt(5)+rate/sp.sqrt(power))**2)
        out["shear_bound_at_either_hill_bulk"] = str(physical_value(beta+gap, 2, complementary))
    if unique:
        lo = hi = k0
    else:
        lo, hi = bulk_enclosure(alpha, err, complementary, hydrostatic_trials(c, rate))
    out["enclosure_for_all_bulks_at_sharp_shear"] = [str(lo), str(hi)]
    if "bulk" in problem:
        k = coordinate(problem["bulk"], k0)
        if k < kr or k > kv:
            out["at_prescribed_bulk"] = "outside_hill_interval"
        elif sp.simplify(k-k0) == 0:
            out["at_prescribed_bulk"] = "sharp_shear_attained"
        elif k < lo or k > hi:
            out["at_prescribed_bulk"] = "sharp_shear_strictly_excluded"
        else:
            out["at_prescribed_bulk"] = "unresolved_by_this_enclosure"
    if "shear" in problem:
        shear = coordinate(problem["shear"], m0)
        if shear <= 0:
            raise ValueError("shear must be positive")
        near_bounds = None
        if shear == m0:
            near_bounds, near = (lo, hi), {}
        elif (complementary and shear > m0) or (not complementary and shear < m0):
            near = {"excluded_by_sharp_shear": True}
        elif shear < 5/(2*sp.trace(D*s)) or shear > sp.trace(D*c)/10:
            near = {"excluded_by_hill_shear": True}
        else:
            near_bounds = nearby_section(c, s, complementary, roots, green, power, (kr, kv), shear, gaps)
            near = {"material_gap_lower_bound": str(gaps["material"]),
                    "wave_gap_lower_bound": str(gaps["wave"])}
        if near_bounds is not None:
            reported = near_bounds
            if shear != m0 and kr != kv:
                step = (kv-kr)/10**12
                reported = (kr+step*sp.floor((near_bounds[0]-kr)/step),
                            kv-step*sp.floor((kv-near_bounds[1])/step))
            near["bulk_enclosure"] = list(map(str, reported))
        if "bulk" in problem:
            near["prescribed_pair_excluded"] = near_bounds is None or not near_bounds[0] <= k <= near_bounds[1]
        out["at_prescribed_shear"] = near
    if full_transfer and "axis_fractions" in problem:
        from axial_hill_point import moment_error
        axes = axis_distribution(problem["axis_fractions"])
        out["specified_axis_fractions_realize_extremum"] = bool(moment_error(axes) == 0)
    if "test_axial" in problem:
        probe = axial_material(problem["test_axial"])
        convention = problem.get("test_convention", "stiffness")
        if convention not in ("stiffness", "compliance"):
            raise ValueError("test_convention must be stiffness or compliance")
        comp = convention == "compliance"
        test, _, _ = axial_roots(probe, comp)
        report = {}
        for name, proj, factor in (("bulk", J, 3), ("shear", D, 2)):
            root, probe_rate = test[name]
            row = {"axial_modulus": str(physical_value(root, factor, comp))}
            if full_transfer:
                row["squared_effective_response_error_bound"] = "0"
            elif name == "bulk" or quartic != 0:
                row["squared_effective_response_error_bound"] = str(
                    defect_bound(probe, proj, (root, probe_rate), rate))
            if name == "bulk":
                low, high = hydrostatic_trials(probe.inv() if comp else probe, rate)
                row["hydrostatic_stiffness_energy_upper_bound"] = str(3*high)
                row["hydrostatic_compliance_energy_upper_bound"] = str(1/(3*low))
            report[name] = row
        out["same_texture_test"] = report
    return out


def finite_cycles(problem, c):
    """Perform the same sequence of ordinary binary laminations on every material."""
    import numpy as np
    from attainable import kelvin_rotation, laminate
    from axial_hill_point import moment_error

    count = problem["cycles"]
    if type(count) is not int or count < 1:
        raise ValueError("cycles must be a positive integer")
    seven = [["2/15", list(sp.eye(3).col(i))] for i in range(3)]
    seven.extend(["3/20", [1, i, j]] for i in (-1, 1) for j in (-1, 1))
    distribution = axis_distribution(problem.get("axis_fractions", seven))
    exact_design = moment_error(distribution) == 0
    inserted = (count+1)**(-2/3)
    layers = []
    remaining = 1.0
    for weight, direction in distribution:
        if weight == 0:
            continue
        n = np.array(direction/max(abs(v) for v in direction), dtype=float).reshape(3)
        n /= np.linalg.norm(n)
        first = np.eye(3)[np.argmin(np.abs(n))]
        first -= (first @ n)*n
        first /= np.linalg.norm(first)
        rotation = kelvin_rotation(np.column_stack((first, np.cross(n, first), n)))
        remaining -= float(weight)
        fraction = inserted*float(weight)/(1-inserted*remaining)
        layers.append((fraction, n, rotation))

    def simulate(stiffness):
        roots, _, _ = axial_roots(stiffness, False)
        target = np.array(roots["bulk"][0]*J+roots["shear"][0]*D, dtype=float)
        grain = np.array(stiffness, dtype=float)
        steps = [(f, n, r@grain@r.T) for f, n, r in layers]
        effective = steps[0][2]
        for _ in range(count):
            for fraction, n, rotated in steps:
                effective = laminate(effective, rotated, fraction, n)
        return {"stiffness": effective.tolist(),
                "operator_distance_from_axial_roots": float(np.linalg.norm(effective-target, ord=2))}

    out = {"cycles": count, "injected_fraction_per_cycle": inserted, "spherical_fourth_moment": bool(exact_design),
           "surviving_seed_fraction": (1-inserted)**count, "benchmark": simulate(c)}
    if "test_axial" in problem:
        probe = axial_material(problem["test_axial"])
        convention = problem.get("test_convention", "stiffness")
        if convention not in ("stiffness", "compliance"):
            raise ValueError("test_convention must be stiffness or compliance")
        out["test"] = simulate(probe if convention == "stiffness" else probe.inv())
    return out


def evaluate(problem):
    from axial_shear import evaluate as certify
    if sum(name in problem for name in ("stiffness", "axial_stiffness", "axial_compliance")) != 1:
        raise ValueError("specify exactly one of stiffness, axial_stiffness or axial_compliance")
    if "stiffness" not in problem:
        c = (axial_material(problem["axial_stiffness"]) if "axial_stiffness" in problem else
             axial_material(problem["axial_compliance"]).inv())
        problem = dict(problem, stiffness=c.tolist())
    result = certify(problem)
    if "cycles" in problem:
        c = sp.Matrix([[sp.Rational(Fraction(v)) for v in row] for row in problem["stiffness"]])
        result["finite_laminate"] = finite_cycles(problem, c)
    return result


def check_examples():
    q = sp.Rational
    cases = [("minimum", ["29/30", "-3/20", "23/30", "331153/291060", "49/50"],
              sp.S.Half, (90*sp.sqrt(77)-350)/1253),
             ("maximum", [1, "1/2000", 1, "5066081/5996000", "1/2"], q(5, 7),
              (2000*sp.sqrt(2249999)-1000000)/5999997)]
    out = {}
    for name, constants, shear, bulk in cases:
        s = axial_material(constants)
        kr, kv = 1/TRACE.dot(s*TRACE), TRACE.dot(s.inv()*TRACE)/9
        report = evaluate({"axial_compliance": constants, "bulk": str(kr), "test_axial": [2, "1/3", 3, 4, 5],
                           "axis_fractions": [["1/3", list(sp.eye(3).col(i))] for i in range(3)]})
        row = report[name+"_shear_section"]
        if (not report["unique_bulk_at_global_shear_"+name] or not row["all_axial_reassignments_certified"]
                or sp.simplify(sp.sympify(row["attained_bulk"])-bulk) != 0
                or sp.simplify(sp.sympify(row["sharp_shear"])-shear) != 0
                or not kr < bulk < kv or row["at_prescribed_bulk"] != "sharp_shear_strictly_excluded"
                or row["specified_axis_fractions_realize_extremum"]
                or any(v["squared_effective_response_error_bound"] != "0"
                       for v in row["same_texture_test"].values())):
            raise ArithmeticError("a sharp non-Hill axial section failed")
        if not 5/(2*sp.trace(D*s)) < shear < sp.trace(D*s.inv())/10:
            raise ArithmeticError("the certified extremum should be strictly between the Hill shears")
        side_bound = sp.sympify(row["shear_bound_at_either_hill_bulk"])
        if (name == "minimum" and side_bound <= q(5000131, 10**7)
                or name == "maximum" and side_bound >= q(714191, 10**6)):
            raise ArithmeticError("the shear gap at the Hill bulks failed")
        out[name] = {"hill_bulk_interval": list(map(str, (kr, kv))), **row}

    constants = ["29/30", "-3/20", "23/30", "6637/5940", 1]
    s = axial_material(constants)
    row = evaluate({"stiffness": s.inv().tolist(), "test_axial": constants, "test_convention": "compliance",
                    "bulk": "460/1253", "shear": "500000001/1000000000"})["minimum_shear_section"]
    if (sp.sympify(row["shear_amplitude"]) != q(493, 495) or row["all_axial_reassignments_certified"]
            or row["same_texture_test"]["shear"]["squared_effective_response_error_bound"] != "0"):
        raise ArithmeticError("the unconditional amplitude comparison is wrong")
    lo, hi = map(sp.sympify, row["enclosure_for_all_bulks_at_sharp_shear"])
    nearby = row["at_prescribed_shear"]
    if ((lo, hi) != (q(3973580, 11324527), q(87415240, 248944787))
            or not lo < sp.sympify(row["attained_bulk"]) < hi
            or not nearby["prescribed_pair_excluded"]
            or not q(350448, 10**6) < sp.sympify(nearby["bulk_enclosure"][0]) < lo
            or not hi < sp.sympify(nearby["bulk_enclosure"][1]) < q(352430, 10**6)):
        raise ArithmeticError("the bulk comparison failed at or near a sharp shear")

    from axial_hill_point import check_gradient_symbol
    check_gradient_symbol()
    x, y, v, j = sp.symbols("x y v j")
    u = (y-3*x)*(x+y)**3
    if sp.expand(27*u-16*(y**4-81*x**4)-(3*x-y)**2*(135*x**2+66*x*y+11*y**2)) != 0:
        raise ArithmeticError("fourth-power multiplier inequality failed")
    # Compare the two independent coefficients of Phi and A in the minors.
    if (sp.expand(v*(y-1)+j*y*(v-1)+v+j*y-(j+1)*v*y) != 0
            or sp.expand((v-1)*(y-1)+(v-1)+(y-1)-(v*y-1)) != 0):
        raise ArithmeticError("the fourth-derivative recursion failed")
    numerical = finite_cycles({"cycles": 512, "test_axial": [2, "1/3", 3, 4, 5]}, s.inv())
    if (not numerical["spherical_fourth_moment"]
            or numerical["benchmark"]["operator_distance_from_axial_roots"] >= 0.003
            or numerical["test"]["operator_distance_from_axial_roots"] >= 0.02):
        raise ArithmeticError("the explicit seven-axis laminates missed their two targets")
    return out


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
