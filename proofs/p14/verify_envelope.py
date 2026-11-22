"""Optimized 3D quadratic translation bounds for strictly ordered elastic phases."""

from functools import lru_cache
import sympy as sp

from verify_bounds import Q, phase_energy, shifted_mean, translation_maps, wave_indices


def shear_envelope(x):
    lower = (459*x**2 - 1896*x - 1960) / (81*x**2 + 786*x - 5080)
    upper = 6*(1043*x**2 - 158*x - 256) / (1821*x**2 + 3004*x + 448)
    return lower, upper


def comparison_envelope(x):
    # Smallest and largest geometrical parameters allowed by the bulk bounds.
    v = Q(3, 2) - 3*x/8
    u = 3 - 8/(3*x)
    return (15 + 104*v)/(46*v + 80*v**2), (208*u + 15*u**2)/(160 + 46*u)


@lru_cache(maxsize=None)
def axial_wave_data(upper, reference_phase=None):
    """Reduce the reference energy on the 18-dimensional compatible wave space."""
    if reference_phase is None:
        reference_phase = (2, 2) if upper else (1, 1)
    reference = phase_energy(*reference_phase, upper)
    indices = wave_indices(upper)
    inverse = reference.extract(indices, indices).inv()
    maps = [translation_maps(*direction) for direction in sp.eye(3).tolist()]
    scalar = maps[0][1][:, indices]
    unpenalized = (scalar * inverse * scalar.T).inv()
    lift = inverse * scalar.T * unpenalized
    residual = inverse - lift * scalar * inverse
    u = [tensor[:, indices] for tensor, _ in maps]

    # Mutually orthogonal real weight spaces for rotations around e3.
    weights = (
        sp.diag(-1, -1, 2),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
    )
    norms = []
    for z in weights:
        vector = z.reshape(9, 1)
        rows = sp.Matrix.vstack(*(vector.T * tensor for tensor in u))
        norms.append(rows * residual * rows.T / vector.dot(vector))
    axial = sp.Matrix.vstack(*(weights[0].reshape(9, 1).T * tensor * lift for tensor in u))
    return unpenalized, norms, axial


def minimum_of_quadratics(quadratics, variable):
    """Minimum over the real line of the maximum of positive definite quadratics."""
    polynomials = [sp.Poly(q, variable) for q in quadratics]
    candidates = set()
    for index, poly in enumerate(polynomials):
        candidates.add(-poly.nth(1)/(2*poly.nth(2)))
        for previous in polynomials[:index]:
            roots = poly - previous
            if roots.degree() > 0:
                candidates.update(roots.real_roots())
    return min(max(poly.eval(t) for poly in polynomials) for t in candidates)


@lru_cache(maxsize=32)
def ordered_wave_family(stiff, soft, upper):
    """Wave-test denominators as quadratics in direction and affine in bulk deficit."""
    k1,m1 = map(Q,stiff)
    k2,m2 = map(Q,soft)
    if upper:
        reference = (k1,m1)
        d,e,g = 2*(m1-m2),(1/k2-1/k1)/3,(1/m2-1/m1)/2
        offset = sp.diag(k2-k1,(1/m2-1/m1)/10)
    else:
        reference = (k2,m2)
        d,e,g = (1/m2-1/m1)/2,3*(k1-k2),2*(m1-m2)
        offset = sp.diag((1/k1-1/k2)/9,2*(m1-m2)/5)
    base,norms,axial = axial_wave_data(upper,reference)
    alpha,beta = axial[0,0],axial[1:,1]
    phase_cost = sp.diag(3/e,7/(12*g))
    axial_mode = norms[0][1:,1:]
    constraints = [(wave[0,0],wave[1:,1:]) for wave in norms[1:]]
    for scalar in (base,base+offset):
        constraints.append((alpha**2/(6*scalar[0,0]),axial_mode+beta*beta.T/(6*scalar[1,1])))
    t = sp.Symbol("t",real=True)
    if beta[0] != 0:
        direction = sp.Matrix([(1-beta[1]*t)/beta[0],t])
    elif beta[1] != 0:
        direction = sp.Matrix([t,1/beta[1]])
    else:
        return base[1,1],()
    family = []
    for ell,block in constraints:
        assert 1-ell*d>0
        ellipse = (block+ell*d*phase_cost)/(1-ell*d)
        coefficients = []
        for matrix in (alpha**2*d*(ellipse+phase_cost),6*(axial_mode-ellipse)):
            polynomial = sp.Poly((direction.T*matrix*direction)[0],t)
            coefficients.append(tuple(polynomial.nth(i) for i in range(3)))
        family.append(tuple(coefficients))
    return base[1,1],tuple(family)


def ordered_shear_bounds(stiff, soft, x):
    """Sharp bounds within the two scalar translation tests, in Y-coordinates.

    Supply rational (bulk, shear) for the stiffer and softer phases and a rational
    bulk transform x in the Hashin-Shtrikman interval. Results use exact arithmetic.
    """
    k1,m1 = map(Q,stiff)
    k2,m2 = map(Q,soft)
    x = Q(x)
    if not (k1>k2>0 and m1>m2>0 and 4*m2/3<=x<=4*m1/3):
        raise ValueError("Use strictly ordered positive phases and x in the bulk interval.")
    t = sp.Symbol("t",real=True)
    bounds = []
    for upper in (False,True):
        base,family = ordered_wave_family((k1,m1),(k2,m2),upper)
        h = 4*m1/3-x if upper else 1/(12*m2)-1/(9*x)
        gain = sp.S.Zero
        if h and family:
            quadratics = [sum((a+h*b)*t**i for i,(a,b) in enumerate(zip(constant,slope)))
                          for constant,slope in family]
            gain = h/minimum_of_quadratics(quadratics,t)
        bound = 1/(10*(base+gain)-1/m1) if upper else 5*(base+gain)/2-m2
        bounds.append(sp.factor(bound))
    return tuple(bounds)


def assert_positive_on_line(expr, variable):
    """Certify strict positivity of a rational function on the real line."""
    numerator, denominator = sp.fraction(sp.cancel(expr))
    assert expr.subs(variable, 0) > 0
    for factor in (numerator, denominator):
        poly = sp.Poly(factor, variable)
        assert poly.degree() == 0 or poly.count_roots(-sp.oo, sp.oo) == 0


def assert_positive_in_bulk_interval(expr, x):
    # x=(4+8s)/(3+3s) for 0<s<infinity. Sturm counts include all roots.
    s = sp.Symbol("s", positive=True)
    transformed = sp.cancel(expr.subs(x, (4 + 8*s)/(3 + 3*s)))
    assert transformed.subs(s, 1) > 0
    for part in sp.fraction(transformed):
        polynomial = sp.Poly(part, s)
        while polynomial.degree() > 0 and polynomial.eval(0) == 0:
            polynomial = polynomial.exquo(sp.Poly(s, s))
        assert polynomial.degree() == 0 or polynomial.count_roots(0, sp.oo) == 0


def verify_family(upper):
    x, t = sp.symbols("x t", real=True)
    b_squared = sp.Symbol("b_squared", real=True)
    unpenalized, wave_norms, axial = axial_wave_data(upper)
    # Phase positivity with equality on one of the three traceless tensor copies.
    if upper:
        a_squared = 2*(1 + (18 + 7*t**2/3)*b_squared)
        tight_weight = 1
        phase_offset = (-1, Q(1, 20))
        bulk_deficit = Q(8, 3) - x
        chosen_t = (121*x + 16)/(20*(x + 1))
    else:
        a_squared = (1 + (1 + 7*t**2/24)*b_squared)/4
        tight_weight = 2
        phase_offset = (-Q(1, 18), Q(2, 5))
        bulk_deficit = Q(1, 12) - 1/(9*x)
        chosen_t = 8*(73 - 9*x)/(316 - 87*x)
    direction = sp.Matrix([0, 1, t])
    for block in wave_norms:
        assert block[0, 1] == block[0, 2] == 0
    lambdas = [block[0, 0]*a_squared + (direction.T*block*direction)[0]*b_squared
               for block in wave_norms]
    radius = sp.factor(sp.solve(lambdas[tight_weight] - 1, b_squared)[0])
    a_squared = sp.factor(a_squared.subs(b_squared, radius))
    assert_positive_on_line(radius, t)
    assert_positive_on_line(a_squared, t)
    slacks = [sp.factor(1 - value.subs(b_squared, radius)) for value in lambdas]
    assert slacks[tight_weight] == 0
    for index in {0, 1, 2} - {tight_weight}:
        assert_positive_on_line(slacks[index], t)

    # The correction to the scalar penalty is dd^T / [6(1-lambda_0)].
    assert axial[0, 1] == axial[1, 0] == axial[2, 0] == 0
    d1_sq = axial[0, 0]**2 * a_squared
    d2_sq = (direction.T * axial)[0, 1]**2 * radius
    denominator = 6*slacks[0]
    b11 = unpenalized[0, 0] - d1_sq/denominator
    b22 = unpenalized[1, 1] - d2_sq/denominator
    b12_sq = d1_sq*d2_sq/denominator**2
    for offset1, offset2 in ((0, 0), phase_offset):
        assert_positive_on_line(sp.factor(b11 + offset1), t)
        assert_positive_on_line(sp.factor((b11 + offset1)*(b22 + offset2) - b12_sq), t)

    # The denominator is affine in the bulk deficit. Check both endpoint
    # quadratics on the entire real t-line to justify the scalar elimination.
    first_minor = sp.factor(d1_sq - denominator*bulk_deficit)
    for endpoint in (Q(4, 3), Q(8, 3)):
        assert_positive_on_line(sp.factor(first_minor.subs(x, endpoint)), t)
    gain = sp.factor(d2_sq*bulk_deficit/first_minor)
    assert sp.factor(sp.diff(gain, t).subs(t, chosen_t)) == 0
    optimum = sp.factor(gain.subs(t, chosen_t))
    # After clearing the positive scalar denominator the gap has a double root
    # at the optimizer. The remaining coefficient is positive in the open box.
    gap_factor = sp.factor((optimum - gain)*first_minor*sp.denom(radius)/(t - chosen_t)**2)
    assert t not in gap_factor.free_symbols
    assert_positive_in_bulk_interval(gap_factor, x)
    bound = 1/(Q(9, 17) + 10*optimum) if upper else Q(17, 18) + Q(5, 2)*optimum
    result = shear_envelope(x)[int(upper)]
    assert sp.cancel(bound - result) == 0
    return result


def verify_optimized_envelope():
    x = sp.Symbol("x", real=True)
    lower, upper = verify_family(False), verify_family(True)
    old_lower, old_upper = comparison_envelope(x)
    for improvement in (lower - old_lower, old_upper - upper):
        assert_positive_in_bulk_interval(improvement, x)
        assert all(sp.cancel(improvement.subs(x, end)) == 0 for end in (Q(4, 3), Q(8, 3)))
    for bulk_variable, curve, expected in ((Q(16, 9), upper, Q(8087, 5716)),
                                           (Q(2), lower, Q(6121, 4346))):
        effective = Q(3, 2) - Q(1, 4)/(Q(3, 2) + curve.subs(x, bulk_variable))
        assert effective == expected
    for value in (Q(4, 3), Q(16, 9), Q(2), Q(8, 3)):
        assert ordered_shear_bounds((2, 2), (1, 1), value) == shear_envelope(value)
    # A second pair of phases has distinct bulk-to-shear ratios.
    yl, yu = ordered_shear_bounds((5, 3), (2, 1), Q(8, 3))
    assert (yl, yu) == (Q(514, 341), Q(7086, 2723))
    assert shifted_mean(5, 2, Q(1, 2), Q(8, 3)) == Q(116, 37)
    # The largest geometrical parameter allowed by this bulk is zeta=3/4.
    zeta = Q(3, 4)
    k, m = 2 + 3*zeta, 1 + 2*zeta
    m_eta = 1 + 2*(16 + 5*zeta)/21
    old = (3*m_eta*(6*k + 7*m) - 5*m**2)/(6*(2*k - m) + 30*m_eta)
    physical = tuple(shifted_mean(3, 1, Q(1, 2), y) for y in (yl, yu, old))
    assert physical == (Q(2051, 1196), Q(22341, 12532), Q(29346, 16387))
    print("Both optimized envelopes strictly improve the comparison throughout the open bulk interval.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_optimized_envelope()
