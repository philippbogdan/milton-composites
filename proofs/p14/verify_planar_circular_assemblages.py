"""Exact checks for radial disk fields and the planar/spatial all-fraction sections."""

from fractions import Fraction as F
from math import comb

import sympy as sp

from angular_shear_sections import shift_parts
from finite_staircase_sections import (
    attainable_interval, cubic_axis_shear, elastic, gaussian_sums, moment_data,
    shear_shift, shifted,
)


def equal(left, right):
    assert sp.factor(left - right) == 0


def check_radial_transforms():
    t = sp.symbols("t", positive=True)
    profile = sp.Function("c")(t)
    mass = sp.Function("M")(t)
    moment = sp.Function("B")(t)
    u = profile - mass/t
    w = profile + 2*mass/t - 6*moment/t**2
    # For spin j, the multiplier sends v to h of spin j+2. In area coordinates
    # the two complex-derivative equations reduce to 2t h'+(j+2)h=2t v'-jv.
    derivatives = {mass.diff(t): profile, moment.diff(t): t*profile}
    equal((2*t*(u-profile).diff(t) + 2*u).subs(derivatives), 0)
    equal((2*t*(w-u).diff(t) + 4*w + 2*u).subs(derivatives), 0)
    g = sp.Function("g")(t)
    tail = sp.Function("J")(t)
    inverse = g - tail
    equal((2*t*(g-inverse).diff(t) + 2*g).subs(tail.diff(t), -g/t), 0)

    p, a, b, d = sp.symbols("p a b d", positive=True)
    variance = p*(1-p)
    ring = 2*p/t - 3*p**2/t**2
    self_energy = sp.integrate(ring**2, (t, p, 1))
    equal(self_energy, variance*(1-3*p+3*p**2))
    equal(sp.integrate((3*variance/t**2)**2, (t, 1, sp.oo)), variance-self_energy)
    equal(p*(variance-self_energy)/variance, 3*p**2*(1-p))

    # In the triple disk p=1-b+a. Compute both fields from the primitives.
    p_triple = 1-b+a
    u_outer = u.subs({profile: 1, mass: a+t-b})
    w_outer = w.subs({profile: 1, mass: a+t-b, moment: (a**2+t**2-b**2)/2})
    fourth_source = u_outer - 3*sp.integrate((b-a), (t, b, t))/t**2
    equal(w_outer - d*fourth_source,
          (b-a)*(-2*(1-d)/t+3*(a+(1-d)*b)/t**2))
    w_ext = w.subs({profile: p_triple, mass: p_triple*t,
                    moment: (a**2+1-b**2+p_triple*(t**2-1))/2})
    equal(w_ext, -3*(b-a)*(1-a-b)/t**2)
    z = sp.integrate(u_outer**2, (t, b, 1))/(p_triple*(1-p_triple))
    equal(a/b, p_triple*(1-z))
    equal(sp.integrate(u_outer/t, (t, b, 1)), z*p_triple)
    neutral = {a: p/2, b: 1-p/2}
    equal(z.subs(neutral), (1-p)/(2-p))
    share = (sp.integrate(w_outer**2, (t, b, 1))/variance).subs(neutral)
    equal(share, (1-p)*(p**2+2*p+4)/(2-p)**3)
    equal(share.subs(p, sp.Rational(1, 2)), sp.Rational(7, 9))
    print("Radial multipliers, disk energy, triple-shell residual and neutral example.")


def check_refill():
    a, p, variance, self_energy, extra, core, initial = sp.symbols(
        "a p V E_s extra core initial"
    )
    defect = p*extra - core
    exterior = a*variance - a*self_energy - extra
    increment = p*exterior + core
    equal(increment, a*p*(variance-self_energy)-defect)
    limit = increment/a
    surviving = sp.symbols("surviving")
    def result(remainder):
        return (1-remainder)*limit + remainder*initial
    equal(increment + (1-a)*result(surviving), result((1-a)*surviving))
    print("Core-energy addition under refill and its closed recurrence.")


def check_fraction_inequality():
    # After division by 1-g the truncated logarithm gives L(g) in the note.
    degree = 22
    coefficients = [F(0)]*(degree+1)
    for j in range(20):
        term = F(2, j+1) - int(j == 0)
        coefficients[j] += term
        coefficients[j+2] += 3*term
        coefficients[j+3] -= 3*term
    coefficients[2] -= 6
    bernstein = [sum(coefficients[j]*F(comb(i, j), comb(degree, j))
                     for j in range(i+1)) for i in range(degree+1)]
    assert min(bernstein) == F(110072279, 1792502712) > 0
    R = sp.symbols("R", positive=True)
    odds = lambda x: x/(1-x)
    r = 3*R/(2+R)
    equal(odds(r), 3*odds(R)/2)
    equal(odds(r)*sp.Rational(3, 4), 9*odds(R)/8)
    equal(odds(r)/sp.Rational(3, 4), 2*odds(R))
    print("Strict all-fraction staircase surplus, checked with 23 rational Bernstein coefficients.")


def spatial_shifts(k, m, l, n):
    num, den = shift_parts(3, False, l, n, m)
    inv_num, inv_den = shift_parts(3, True, 1/k, 1/m, 1/n)
    return num/den, inv_den/inv_num


def check_spatial_sign_and_translation():
    x, c, bulk, n0 = sp.symbols("x c bulk n0", positive=True)
    n, m = 1/(1+x), sp.S.One
    l, k = n/3, 1/(3/n+c*x)
    low, high = spatial_shifts(k, m, l, n)
    equal(high-low, x*((6888+2096*c)*x**2+(14049+1806*c)*x+7161-490*c)/
          (2*(1+x)*(40*x+49)*((6+2*c)*x**2+(153+42*c)*x+147)))
    assert 7161-490*F(1, 2) > 0
    equal(shear_shift(3, bulk, n0) - 2*n0/3, 5*bulk*n0/(6*(bulk+2*n0)))
    tau = 1-3*x
    equal(1/l+tau, 4)
    equal(1/k+tau, 4+c*x)
    equal((1/m-tau)/(1/n-tau), sp.Rational(3, 4))
    print("Positive spatial shift gap at all contrasts and the geometry-preserving translation.")


def gaussian_pair(k, m, n, p, z):
    data = moment_data(k, m, p, z, 2)
    left, right = gaussian_sums(*data)
    return elastic(m, n, p, *data[:2], right), elastic(m, n, p, *data[:2], left)


def check_finite_points():
    half = F(1, 2)
    for k, m, l, n, K, radial, split in (
        (1, 1, 2, 2, F(7, 5), F(153, 112), F(108, 79)),
        (2, 2, 1, 1, F(10, 7), F(156, 113), F(51, 37)),
    ):
        k, m, l, n = map(F, (k, m, l, n))
        assert shifted(half, l, k, m) == K
        disk_band = gaussian_pair(k, m, n, half, F(3, 8))
        split_band = gaussian_pair(k, m, n, half, F(3, 4))
        if n > m:
            assert disk_band[1] == radial < split == split_band[0]
        else:
            assert split_band[1] == split < radial == disk_band[0]

    f, n, m = F(1, 4), half, F(1)
    P = max(f, 1-f)
    R = 3*P**2*(1-P)
    r = 3*R/(2+R)
    l, k = n/3, 1/(3/n+(1-r)*(1/n-1/m)/2)
    assert (k, l) == (F(155, 967), F(1, 6))
    K0, K1 = (shifted(f, l, k, shear) for shear in (n, m))
    S0, S1 = (shifted(f, n, m, shear_shift(2, *phase)) for phase in ((l, n), (k, m)))
    assert (K0, K1, S0, S1) == (F(4997, 30870), F(1459, 9013), F(21, 26), F(3147, 3895))
    lower, upper = (shifted(f, n, m, y) for y in spatial_shifts(k, m, l, n))
    assert (lower, upper) == (F(2467, 2972), F(142693, 170086))
    assert S1 < shifted(f, n, m, shear_shift(3, k, n)) < lower < upper
    for K in (K0, (K0+K1)/2, K1):
        for a, b, share in (((l, n), (k, m), f), ((k, m), (l, n), 1-f)):
            lo, hi = attainable_interval(2, a, b, share, K, certified_cells=True)
            assert lo <= S0 < S1 <= hi
    print("Both half-area disk exclusions and the exact quarter-area section in both phase orders.")


def check_reverse_sections():
    A, b, y, mu = sp.symbols("A b y mu", positive=True)
    inverse_bulk = lambda shear_shift, shear: 4*shear*(3*shear_shift-2*shear)/(9*shear-6*shear_shift)
    equal(shear_shift(3, inverse_bulk(y, mu), mu), y)
    shift = shear_shift(3, 1/A, 1/b)
    equal(-shift.diff(b)/shift.diff(A), -(9+16*A/b+16*(A/b)**2)/10)
    C, f = sp.symbols("C f", positive=True)
    q = 1-f
    soft_limit = (2*(1+q*(C-1))+3*(1+q*(C-1)/(1+2*f*(C-1)/3)))/5
    hard_limit = (2*(C+f*(1-C)/(1+q*(1-C)/(2*C)))+
                  3*(C+f*(1-C)/(1+2*q*(1-C)/(3*C))))/5
    soft_margin = soft_limit-shifted(f, 1, C, 2*C/3)
    hard_margin = shifted(f, 1, C, sp.Rational(3, 2))-hard_limit
    first = 5-4*q*(C-1)
    second = 15*q+(22*f+5)*C-(7*f+5)*C**2
    equal(soft_margin, 3*f*q*(C-1)**2*first/
          (5*(2*f*(C-1)+3)*(3*f*(C-1)+2*C+3)))
    equal(hard_margin, 2*f*q*(C-1)**2*second/
          (5*(2*f*(C-1)+5)*(f*(C-1)+C+1)*(2*f*(C-1)+C+2)))
    equal(first.subs(C, sp.Rational(9, 4)), 5*f)
    equal(second.subs(C, sp.Rational(9, 4)), 15*q/16)
    equal(second.subs({f: sp.Rational(1, 2), C: (16+sp.sqrt(511))/17}), 0)

    def margins(k, m, l, n, f):
        low, high = (shifted(f, n, m, shear_shift(3, *phase)) for phase in ((l, n), (k, m)))
        upper_witness = cubic_axis_shear((l, n), (k, m), 1-f)
        lower_witness = cubic_axis_shear((k, m), (l, n), f)
        return low, high, upper_witness-high, low-lower_witness

    k, m, l, n, f = F(1, 4), F(2), F(18), F(1), F(1, 4)
    assert margins(k, m, l, n, f) == (F(215, 128), F(919, 547), F(919, 298662), F(7, 18560))
    assert 1/k-1/l > (1/n-1/m)/2
    assert [shifted(f, l, k, 4*s/3) for s in (n, m)] == [F(516, 715), F(816, 779)]
    lo, hi, left, right = margins(F(1, 1000), F(113, 50), F(1000), F(1), F(1, 2))
    assert lo < hi and min(left, right) > 0
    for f in (F(1, 20), F(1, 4), F(1, 2), F(19, 20)):
        for m in (F(101, 100), F(2), F(9, 4)):
            n = F(1)
            if m/n < F(9, 4):
                y = (2*m/3+3*n/2)/2
                l, k0 = inverse_bulk(y, n), inverse_bulk(y, m)
                k_lim = 1/(1/l+(1/n-1/m)/2)
                assert 0 < k0 < k_lim < l
            for j in range(1, 512):
                if m/n < F(9, 4):
                    k = k0+(k_lim-k0)*F(1, 2**j)
                else:
                    # This subsequence also tends to the limiting matrix shifts.
                    k, l = m/F(2**j), n*F(2**j)
                lo, hi, left, right = margins(k, m, l, n, f)
                if lo < hi and min(left, right) > 0 and 1/k-1/l > (1/n-1/m)/2:
                    break
            else:
                raise AssertionError("No rational realization found in the checked range.")
    print("Inverse spatial shifts, strict planar obstruction and reversed spatial intervals through ratio 9/4.")


if __name__ == "__main__":
    check_radial_transforms()
    check_refill()
    check_fraction_inequality()
    check_spatial_sign_and_translation()
    check_finite_points()
    check_reverse_sections()
