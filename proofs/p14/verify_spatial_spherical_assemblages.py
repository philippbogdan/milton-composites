"""Verify the sharp spherical-class moment, its realizing limit and physical comparisons."""

from fractions import Fraction as F
from math import comb

import sympy as sp

from finite_staircase_sections import (
    elastic, gaussian_sums, log_atanh_lower, moment_data, shear_shift, shifted,
)


def equal(left, right):
    assert sp.factor(left-right) == 0


def check_ball_potentials():
    rho, radius = sp.symbols("rho radius", positive=True)
    inside = rho**4/120-radius**2*rho**2/12
    outside = -radius**3*rho/6-radius**5/(30*rho)

    def laplacian(g):
        return g.diff(rho, 2)+2*g.diff(rho)/rho

    def radial_fourth(g):
        for _ in range(4):
            g = g.diff(rho)/rho
        return rho**4*g

    equal(laplacian(inside), rho**2/6-radius**2/2)
    equal(laplacian(outside), -radius**3/(3*rho))
    equal(laplacian(laplacian(inside)), 1)
    equal(laplacian(laplacian(outside)), 0)
    equal((inside-outside).diff(rho).subs(rho, radius), 0)
    equal((laplacian(inside)-laplacian(outside)).subs(rho, radius), 0)
    equal((laplacian(inside)-laplacian(outside)).diff(rho).subs(rho, radius), 0)
    equal(radial_fourth(inside), 0)
    p = radius**3
    variance = p*(1-p)
    ring = radial_fourth(outside)
    tail = ring-p*ring.subs(radius, 1)
    equal(ring, (5*p/rho**3-7*radius**5/rho**5)/2)
    equal(tail, 7*p*(1-radius**2)/(2*rho**5))
    ring_energy = sp.integrate(3*rho**2*ring**2, (rho, radius, 1))
    exterior_energy = sp.integrate(3*rho**2*tail**2, (rho, 1, sp.oo))
    equal(ring_energy+exterior_energy, variance)
    sphere_share = p*exterior_energy/variance
    equal(sphere_share, 21*p**2*(1-radius**2)**2/(4*(1-p)))
    ratio = sphere_share/(3*p**2*(1-p))
    equal(ratio, 7*(1+radius)**2/(4*(1+radius+radius**2)**2))
    equal(ratio.diff(radius),
          -7*radius*(radius+1)*(radius+2)/(2*(1+radius+radius**2)**3))
    print("Biharmonic potentials, both jumps, normalized self energies and dimension crossover.")


def check_refill_orders():
    # The error is geometric in the unfilled volume and uniform in the fine mean.
    t, remainder = sp.symbols("t remainder", positive=True)
    volume = t**3
    sibling_amplitude = t**5
    per_ball_defect = volume*sibling_amplitude**2
    per_fill_cross = volume*sibling_amplitude
    equal(per_ball_defect/volume, t**10)
    equal(per_fill_cross/volume, t**5)
    equal(volume + (1-volume)*(1-remainder), 1-(1-volume)*remainder)
    print("Geometric sum of core defects and nonzero tensor-mean cross terms.")


def bisect_bernstein(entries):
    left, right = [entries[0]], [entries[-1]]
    while len(entries) > 1:
        entries = [(a+b)/2 for a, b in zip(entries, entries[1:])]
        left.append(entries[0])
        right.append(entries[-1])
    return left, right[::-1]


def bernstein_coefficients(power):
    degree = len(power)-1
    return [sum(power[j]*F(comb(i, j), comb(degree, j)) for j in range(i+1))
            for i in range(degree+1)]


def check_staircase_surplus():
    q = sp.Symbol("q", positive=True)
    p = 1-q
    layer = q*q/p*(sp.Rational(7, 72)*(3*p/q+2*sp.log(q))
                   -sp.Rational(35, 24)*((1+sp.log(2*q/3))/q-1-sp.log(sp.Rational(2, 3))))
    reduced = q*(-sp.Rational(7, 6)+sp.Rational(35, 24)*sp.log(sp.Rational(3, 2))
                 -7*(13+2*p)*sp.log(q)/(72*p))
    equal(sp.expand_log(layer-reduced, force=True), 0)

    terms = 32
    degree = 3*terms+4
    contrast = F(141, 100)
    log_lower = sum(2*F(1, 5)**(2*i+1)/(2*i+1) for i in range(3))
    coefficients = [F(0)]*(degree+1)
    for i, weight in enumerate((1, 2, 3, 2, 1)):
        coefficients[i] += weight*(-F(7, 6)+F(35, 24)*log_lower)
        for j in range(terms):
            coefficients[i+3*j] += F(91*weight, 72*(j+1))
            coefficients[i+3*j+3] += F(14*weight, 72*(j+1))
    for i, weight in enumerate((1, 2, 1)):
        coefficients[6+i] -= contrast*F(21*weight, 4)
    whole = bernstein_coefficients(coefficients)
    pieces = [whole]
    for _ in range(5):
        pieces = [half for part in pieces for half in bisect_bernstein(part)]
    assert min(min(part) for part in pieces) > F(1, 625)
    u, h, delta = sp.symbols("u h delta")
    equal(1/(1+delta*u)-1/(1+delta*h)+delta*(u-h)/(1+delta*h)**2,
          delta**2*(u-h)**2/((1+delta*h)**2*(1+delta*u)))
    print("Spatial staircase beats the sharp spherical statistic by a factor above 1.41 at every fraction.")


def check_common_interval_corners():
    t = sp.Symbol("t", positive=True)
    sphere_factor = (1+t)/(1+t+t*t)
    equal(sp.diff(t**3*sphere_factor**2, t),
          t**2*(1+t)*(t**3+2*t**2+6*t+3)/(1+t+t*t)**3)
    sphere_cap = 2*(1+t+t*t)**2-21*t**6*(1-t**3)*(1+t)**2
    g = t/2
    layer_floor = ((1-g)*(-sp.Rational(7, 12)+7*(13+2*g)*(1+g/2+g*g/3)/72)
                   -sp.Rational(3, 5))
    for polynomial, divisions in ((sphere_cap, 2), (layer_floor, 0)):
        power = sp.Poly(polynomial, t)
        sections = [bernstein_coefficients([F(power.nth(i)) for i in range(power.degree()+1)])]
        for _ in range(divisions):
            sections = [half for section in sections for half in bisect_bernstein(section)]
        assert all(min(section) > 0 for section in sections)

    d = F(1, 100)
    s0 = F(17, 18)
    shift_slope = F(128, 567)
    assert shear_shift(3, F(19, 20), 1+d) == F(167963, 178200) < s0
    equal((shear_shift(3, 1-t, 1+t)-sp.Rational(17, 18))/t, (31-3*t)/(18*(3+t)))
    assert (31-3*d)/(18*(3+d)) > shift_slope*F(11, 20)
    v = lambda k, m: F(32, 175)*(1/(k+4*m/3)-1/m)**2
    vs = v(F(1), F(1))
    assert vs == F(512, 8575) and vs*(1+s0)**2 == shift_slope
    assert v(F(19, 20), 1+d)/vs == F(4563002500, 4842628921) > F(47, 50)
    assert (1+s0)**2/((1+d+s0)*(1+d+s0+shift_slope*F(11, 20)*d)) > F(49, 50)
    assert (1+d)**3 < F(49, 50)*F(11, 10) and 1/(1+d)**3 > F(47, 50)
    assert F(6, 5)*F(47, 50) > F(11, 10)

    from finite_staircase_sections import full_bulk_shears
    # A rational cube as the larger fraction makes both phase bulks rational.
    P = F(4, 5)**3
    R = 21*P*P*(1-F(4, 5)**2)**2/(4*(1-P))
    for f in (P, 1-P):
        for step in (d, d/10):
            m = 1+step
            s1 = s0+shift_slope*F(11, 10)*R*step
            k = 4*m*(3*s1-2*m)/(9*m-6*s1)
            low = shifted(f, F(1), m, s0)
            high = shifted(f, F(1), m, s1)
            assert low < high and F(19, 20) < k < 1-step
            phases = (F(1), F(1)), (k, m)
            assert full_bulk_shears(3, *phases, f) == ((low, high), (low, high))
            assert full_bulk_shears(2, *phases, f) == (None, None)
    print("Sharp spatial common sections outside sphere assemblages at both opposite corners.")


def check_twofold_examples():
    p = F(1, 2)
    lower_root = F(6299, 10000)
    assert lower_root**3 < F(1, 4)
    assert F(21, 8)*(1-lower_root)**2 < F(9, 25)
    w_lower = (1-p)*(-F(7, 6)+F(35, 24)*log_atanh_lower(F(3, 2))+
                     7*(13+2*p)/(72*p)*log_atanh_lower(F(2)))
    assert w_lower > F(13, 20)
    for k, m, l, n, K, sphere_test, layer_test, attained in (
        (1, 1, 2, 2, F(24, 17), F(27213, 19432), F(31463, 22456), F(1401, 1000)),
        (2, 2, 1, 1, F(36, 25), F(8229, 5783), F(1139, 801), F(711, 500)),
    ):
        k, m, l, n = map(F, (k, m, l, n))
        assert shifted(p, l, k, 4*m/3) == K
        base = shifted(p, n, m, shear_shift(3, k, m))
        for z, expected, upper in ((F(9, 25), sphere_test, n > m),
                                   (F(13, 20), layer_test, n < m)):
            data = moment_data(k, m, p, z, 3)
            left, right = gaussian_sums(*data)
            assert elastic(m, n, p, *data[:2], left if upper else right) == expected
        if n > m:
            assert base < sphere_test < attained < layer_test
        else:
            assert layer_test < attained < sphere_test < base
    print("Both exact twofold bulk values, both class exclusions, and both physical witnesses.")


def check_half_volume_common_interval():
    # d=t/[3(1+t)] covers the open interval (0,1/3). The leading coefficients
    # check d=1/3 as well, where this path has ordinary rational phase bulks.
    t = sp.Symbol("t")
    d = t/(3*(1+t))
    p = sp.Rational(1, 2)
    l, n, m = sp.Integer(89), sp.Integer(1), sp.factor(1+d)
    s0 = shear_shift(3, l, n)
    end = shear_shift(3, sp.Integer(5), sp.Rational(4, 3))
    s1 = sp.factor(s0+3*d*(end-s0)+d*(1-3*d)/20)
    k = sp.factor(4*m*(3*s1-2*m)/(9*m-6*s1))
    low, high = (sp.factor(shifted(p, n, m, s)) for s in (s0, s1))

    def bound(bulk, matrix, core, z, side):
        data = tuple(sp.factor(term) for term in moment_data(bulk, matrix, p, z, 3))
        nodes = gaussian_sums(*data)
        return sp.factor(elastic(matrix, core, p, *data[:2], sp.factor(nodes[side])))

    sphere, staircase = sp.Rational(9, 25), sp.Rational(13, 20)
    comparisons = (k, 1/k-1/l-(1-1/m)/2, high-low,
                   high-bound(l, n, m, sphere, 0), bound(l, n, m, staircase, 1)-high,
                   bound(k, m, n, sphere, 1)-low, low-bound(k, m, n, staircase, 0))
    for expr, degree in zip(comparisons, (3, 2, 4, 5, 5, 6, 6)):
        for polynomial in sp.fraction(sp.factor(expr)):
            poly = sp.Poly(polynomial, t)
            assert poly.degree() == degree and all(c >= 0 for c in poly.all_coeffs())
    assert sp.limit(k, t, sp.oo) == 5
    assert sp.limit(low, t, sp.oo) == F(10031, 8676)
    assert sp.limit(high, t, sp.oo) == F(3994, 3453)
    assert tuple(shifted(F(1, 2), F(89), F(5), 4*mu/3) for mu in (F(1), F(4, 3))) == (
        F(1523, 145), F(4757, 439))
    print("At half volume both spatial corners require other geometries throughout 1 < m/n <= 4/3.")


if __name__ == "__main__":
    check_ball_potentials()
    check_refill_orders()
    check_staircase_surplus()
    check_common_interval_corners()
    check_twofold_examples()
    check_half_volume_common_interval()
