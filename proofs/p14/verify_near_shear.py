"""Exact checks of the shared geometry bounds and finite laminate intervals."""

from math import isqrt

import sympy as sp

from attainable import coated_channel, cubic_coating, cubic_trials
from verify_bounds import Q, shifted_mean


def shear_shift(dimension, bulk, shear):
    if dimension == 2:
        return bulk*shear/(bulk + 2*shear)
    return shear*(9*bulk + 8*shear)/(6*(bulk + 2*shear))


def reference(dimension, k1, k2, m, f, z):
    rho = Q(dimension - 1, dimension)
    count = dimension*(dimension + 1)//2 - 1
    c1, c2 = 1/(k1 + 2*rho*m), 1/(k2 + 2*rho*m)
    mean_c = f*c1 + (1-f)*c2
    k0 = 1/mean_c - 2*rho*m
    slope = 2*rho*f*(1-f)*((c1-c2)/mean_c)**2
    loss = 2*f*(1-f)/count*((dimension-1)/(2*m) + rho*(c2 + (c1-c2)*z))
    return k0, slope, loss


def matrix_pair(dimension, matrix, core, fraction_core):
    k, m = matrix
    return (shifted_mean(core[0], k, fraction_core, 2*Q(dimension-1, dimension)*m),
            shifted_mean(core[1], m, fraction_core, shear_shift(dimension, k, m)))


def core_fraction(dimension, bulk, matrix, core_bulk):
    k, m = matrix
    b = 2*Q(dimension-1, dimension)*m
    return (bulk-k)*(core_bulk+b)/((core_bulk-k)*(bulk+b))


def edge_shears(dimension, matrix, core, p):
    """Two certified attainable isotropic shears at the same extremal bulk."""
    k, m = matrix
    delta = core[1] - m
    rho = Q(dimension-1, dimension)
    w = Q(2, dimension+2)
    first = 2/(dimension*(k+2*rho*m))
    second = 2/(dimension*m)

    def g(gamma):
        return m + p*delta/(1+(1-p)*gamma*delta)

    a, b = g(first), g(second)
    uniform = g(w*first + (1-w)*second)
    if delta > 0:
        return uniform, 1/(w/a + (1-w)/b)
    return w*a + (1-w)*b, uniform


def sqrt_floor(value, scale=10**10):
    numerator, denominator = map(int, sp.fraction(value))
    return Q(isqrt((numerator*scale**2)//denominator), scale)


def shear_quotient_data(dimension, k1, k2, m, delta, z_limits):
    """Worst first moment and a lower variance bound, normalized by f*(1-f)."""
    # L(z)/(f*(1-f)) is independent of f.
    coefficients = [4*reference(dimension, k1, k2, m, Q(1,2), z)[2] for z in z_limits]
    worst = max(coefficients) if delta > 0 else min(coefficients)
    if dimension == 2:
        return worst, 0

    c1, c2 = 1/(k1+4*m/3), 1/(k2+4*m/3)
    smallest_c = min(c2+(c1-c2)*z for z in z_limits)
    lo = z_limits[0]
    # Monotone interval bounds for the two square roots in (9), rounded
    # outwards with rational arithmetic.
    root_arg = (Q(16,9)-Q(32,63)*lo)*(1-lo)
    root_upper = sqrt_floor(root_arg)
    if root_upper**2 < root_arg:
        root_upper += Q(1,10**10)
    projected = sqrt_floor(Q(2,63))*(4*smallest_c+3/m) - abs(c1-c2)*root_upper
    variance = lo*max(0, projected)**2/5
    return worst, min(1, m/(m+delta))*variance


def shear_quotient_lower(dimension, k1, k2, m, delta, f, z_limits):
    """Uniform bound on (shear-m)/delta over a whole geometrical interval."""
    coefficient, variance = shear_quotient_data(dimension, k1, k2, m, delta, z_limits)
    largest = 1+(1-f)*delta*coefficient
    return f/largest + delta**2*f*(1-f)*variance/largest**2


def square_coating(matrix, core, fraction_core, axis_weight):
    k, m = matrix
    k_core, a, b = core
    first = axis_weight/(k+m) + (1-axis_weight)/m
    second = (1-axis_weight)/(k+m) + axis_weight/m
    return (coated_channel(k, k_core, fraction_core, 1/(k+m)),
            coated_channel(m, a, fraction_core, first),
            coated_channel(m, b, fraction_core, second))


def nested_trials(dimension, phase1, phase2, f, bulk, y_bulk):
    rho = Q(dimension-1, dimension)
    shift1, shift2 = 2*rho*phase1[1], 2*rho*phase2[1]
    coating = square_coating if dimension == 2 else cubic_coating
    weights = (0, Q(2,dimension+2), 1)
    upper_trials, lower_trials = [], []
    for outer_is_first in (False, True):
        outer, inner = (phase1, phase2) if outer_is_first else (phase2, phase1)
        k = outer[0]
        t = ((1/(k+y_bulk)-1/(k+shift2))/(1/(k+shift1)-1/(k+shift2)))
        p = f*(1-t) if outer_is_first else (1-f)*t
        q = (1-f)/(1-p) if outer_is_first else f/(1-p)
        assert 0 <= p <= 1 and 0 <= q <= 1
        assert (1-q+q*p if outer_is_first else q*(1-p)) == f
        for u in weights:
            seed = coating(inner, (*outer, outer[1]), p, u)
            for v in weights:
                k_star, a, b = coating(outer, seed, q, v)
                assert k_star == bulk
                if dimension == 2:
                    # Voigt and Reuss are within fourth order of one another.
                    upper, lower = (a+b)/2, 2*a*b/(a+b)
                else:
                    upper, lower = cubic_trials(k_star, a, b)
                upper_trials.append(upper)
                lower_trials.append(lower)
    return min(upper_trials), max(lower_trials)


def finite_example(dimension, phase1, phase2, f, bulk):
    """Inner interval and refined outer interval at the exact prescribed bulk."""
    k1, m1 = phase1
    k2, m2 = phase2
    delta = m1 - m2
    rho = Q(dimension-1, dimension)
    # Invert the bulk shifted mean to obtain the arithmetic and harmonic z limits.
    y_bulk = f*(1-f)*(k1-k2)**2/(f*k1+(1-f)*k2-bulk) - ((1-f)*k1+f*k2)
    x = y_bulk/(2*rho)
    z_arithmetic = (x-m2)/delta
    if dimension == 2:
        k_max = max(k1, k2)
        z_arithmetic *= (m1+k_max)/(x+k_max)
    z_limits = sorted((z_arithmetic, m1*(x-m2)/(delta*x)))
    assert 0 <= z_limits[0] <= z_limits[1] <= 1
    forward = shear_quotient_lower(dimension, k1, k2, m2, delta, f, z_limits)
    reverse_limits = [1-z for z in reversed(z_limits)]
    reverse = shear_quotient_lower(dimension, k2, k1, m1, -delta, 1-f, reverse_limits)
    outer = tuple(sorted((m2 + delta*forward, m1 - delta*reverse)))

    edge1 = matrix_pair(dimension, phase1, phase2, 1-f)
    edge2 = matrix_pair(dimension, phase2, phase1, f)
    shears1 = edge_shears(dimension, phase1, phase2, 1-f)
    shears2 = edge_shears(dimension, phase2, phase1, f)
    attained = []
    for km, mc, kc, uc in ((edge1[0], shears1, edge2[0], shears2),
                            (edge2[0], shears2, edge1[0], shears1)):
        for um in mc:
            for u in uc:
                p = core_fraction(dimension, bulk, (km, um), kc)
                assert 0 <= p <= 1 and p*f + (1-p)*f == f
                exact_bulk, shear = matrix_pair(dimension, (km, um), (kc, u), p)
                assert exact_bulk == bulk
                attained.append(shear)
    nested_low, nested_high = nested_trials(dimension, phase1, phase2, f, bulk, y_bulk)
    inner = min(min(attained), nested_low), max(max(attained), nested_high)
    assert outer[0] <= inner[0] < inner[1] <= outer[1]
    return inner, outer


def opposite_comparison(t):
    """Berryman–Milton Y-shear bounds for the spatial example at bulk shift t."""
    z = 11*t/(10+t)
    lower = (1088*z+2695)/(2*(1155+821*z-80*z**2))
    upper = (13250-6247*t-150*t**2)/(20*(545-209*t))
    return lower, upper


def verify_opposite_ordering():
    x, z = sp.symbols("x z", real=True)
    k, m = sp.symbols("k m", positive=True)
    reference_shift = shear_shift(3,k,m)
    direct = (8*m*(6*k+7*m)+15*m*k)/(2*(21*k+2*m+40*m))
    reciprocal = (8*(6/m+7/k)+15/m)/(2*((21/m+2/k)/m+40/(m*k)))
    assert sp.cancel(direct-reference_shift) == sp.cancel(reciprocal-reference_shift) == 0
    mk, mm = 3-2*z, 1+z/10
    ik, im = (1+2*z)/3, 1-z/11
    low = (8*(6*im+7*ik)+15)/(2*(21*im+2*ik+40*im*ik))
    high = (8*Q(11,10)*(6*mk+7*mm)+15*mk*mm)/(2*(21*mk+2*mm+44))
    z_high = 11*x/(10+x)
    upper_poly = 6270*z**2-32700*z-127073
    lower_poly = 17408*z**2+86240*z-191191
    assert sp.cancel(low.diff(z)-5*lower_poly/(2*(80*z**2-821*z-1155)**2)) == 0
    assert sp.cancel(high.diff(z)-upper_poly/(4*(209*z-545)**2)) == 0
    assert lower_poly.subs(z,1) < 0 and 6270-127073 < 0
    lower, upper = opposite_comparison(x)
    assert sp.cancel(low.subs(z,z_high)-lower) == sp.cancel(high.subs(z,x)-upper) == 0

    lower_poly = 63359*x**2+1044540*x-536900
    upper_poly = 9900*x**2+812250*x-293077
    gamma_f = 4*reference(3,Q(1),Q(3),Q(1),Q(1,2),z_high)[2]
    gamma_r = 4*reference(3,Q(3),Q(1),Q(11,10),Q(1,2),1-x)[2]
    margin_f = -x*lower_poly/(11375*(x+10)*(57*x**2+1456*x+1820))
    margin_r = 2*(x-1)*upper_poly/(136345*(30*x**2+2169*x-5048))
    assert sp.cancel((1/(1+lower)-gamma_f)/10-margin_f) == 0
    assert sp.cancel((gamma_r-1/(Q(11,10)+upper))/10-margin_r) == 0
    assert lower_poly.subs(x,Q(9,20)) < 0 < upper_poly.subs(x,Q(2,5))

    # Every subinterval is certified at both endpoints of the affine fraction
    # dependence. The comparison test uses the strongest comparison on the cell.
    left, right, count = Q(1,10), Q(3,4), 300
    for i in range(count):
        a, b = (left+(right-left)*j/count for j in (i,i+1))
        limits = (a, 11*b/(10+b))
        for k1, k2, m, delta, interval, comparison, margin in (
            (Q(1), Q(3), Q(1), Q(1,10), limits, opposite_comparison(a)[0], Q(49,10**6)),
            (Q(3), Q(1), Q(11,10), Q(-1,10), (1-limits[1],1-a),
             opposite_comparison(b)[1], Q(30,10**6)),
        ):
            gamma, variance = shear_quotient_data(3,k1,k2,m,delta,interval)
            benchmark = 1/(m+comparison)
            for h in (0,1):
                difference = (delta*(benchmark-gamma)*(1+h*delta*gamma)
                              + delta**2*variance*(1+h*delta*benchmark))
                assert difference > margin
    print("At every original fraction the bounds improve the spatial opposite-ordering comparison "
          "at all interior bulk shifts, on both sides throughout 1/10 through 3/4.")


def verify_fixed_geometry(dimension):
    delta = sp.symbols("delta", real=True)
    k1, k2, m = Q(1), Q(3), Q(1)
    f, z = Q(4,7), Q(1,2)
    phase1, phase2 = (k1, m+delta), (k2,m)
    inner = matrix_pair(dimension, phase2, phase1, Q(2,7))
    bulk, shear = map(sp.cancel, matrix_pair(dimension, phase1, inner, Q(3,5)))
    k0, slope, loss = reference(dimension,k1,k2,m,f,z)
    assert bulk.diff(delta).subs(delta,0) == slope*z
    assert shear.diff(delta,2).subs(delta,0)/2 == -loss
    central = shear.diff(delta,3).subs(delta,0)/6-loss**2/f
    _, variance = shear_quotient_data(dimension,k1,k2,m,Q(0),(z,z))
    assert central >= f*(1-f)*variance
    for contrast in (Q(-3,4), Q(-1,10), Q(1,10), Q(1), Q(5)):
        ratios = sorted((Q(1),m/(m+contrast)))
        k, u = bulk.subs(delta,contrast), shear.subs(delta,contrast)
        assert ratios[0]*slope*z <= (k-k0)/contrast <= ratios[1]*slope*z
        assert ratios[0]*loss <= (m+f*contrast-u)/contrast**2 <= ratios[1]*loss
        q = (u-m)/contrast
        assert q >= shear_quotient_lower(dimension,k1,k2,m,contrast,f,(z,z))
        assert 1-q >= shear_quotient_lower(dimension,k2,k1,m+contrast,-contrast,1-f,(1-z,1-z))


def verify_near_shear():
    z, delta = sp.symbols("z delta", real=True)
    for d in (2, 3):
        verify_fixed_geometry(d)
        rho = Q(d-1, d)
        count = d*(d+1)//2 - 1
        # A Cartesian deviatoric basis, with transverse, diagonal, and axial modes.
        axes = list(sp.eye(d).columnspace())
        n = axes[-1]
        basis = [sp.diag(*([1]*j + [-j] + [0]*(d-j-1))) for j in range(1, d)]
        basis.extend(a*b.T+b*a.T for i, a in enumerate(axes) for b in axes[i+1:])
        assert len(basis) == count
        transverse = sp.eye(d) - n*n.T
        assert sum((transverse*e*n).norm()**2/e.norm()**2 for e in basis) == Q(d-1, 2)
        assert sum((n.T*e*n)[0]**2/e.norm()**2 for e in basis) == rho
        if d == 3:
            a, u = sp.symbols("a u", positive=True)
            q = n*n.T-sp.eye(3)/3
            basis = [e/e.norm() for e in basis]
            jordan = sp.Matrix([[(b*(q*e+e*q)/2).trace() for e in basis] for b in basis])
            green = sp.Matrix([[2*a*(b*q).trace()*(e*q).trace()
                                + 2*u*(transverse*b*n).dot(transverse*e*n)
                                for e in basis] for b in basis])
            assert jordan.trace() == 0 and jordan.norm()**2 == Q(7,18)
            assert sp.expand((green*jordan).trace()**2/jordan.norm()**2
                             - Q(2,63)*(4*a+3*u)**2) == 0

        for k1, k2, m, f in ((Q(2), Q(1), Q(1), Q(1, 2)),
                               (Q(1), Q(3), Q(1), Q(2, 5))):
            k0, slope, loss = reference(d, k1, k2, m, f, z)
            shifted_bulk = shifted_mean(k1,k2,z,2*rho*m)
            assert sp.cancel(loss/(f*(1-f))-1/(m+shear_shift(d,shifted_bulk,m))) == 0
            k_tilde = (1-f)*k1+f*k2
            bulk_span = (2*rho*f*(1-f)*delta*(k1-k2)**2
                         /((k_tilde+2*rho*m)*(k_tilde+2*rho*(m+delta))))
            assert sp.cancel(shifted_mean(k1,k2,f,2*rho*(m+delta))-k0-bulk_span) == 0
            ka, kh = f*k1+(1-f)*k2, 1/(f/k1+(1-f)/k2)
            plus, minus = ka-k0, (k0-kh)/m
            mass = slope*z
            k_upper = k0 + delta*mass*plus/(plus+delta*mass)
            k_lower = k0 + delta*m*mass*minus/((m+delta)*minus-delta*mass)
            harm = 1/(z/(m+delta)+(1-z)/m)
            assert sp.cancel(k_upper - shifted_mean(k1, k2, f, 2*rho*(m+z*delta))) == 0
            assert sp.cancel(k_lower - shifted_mean(k1, k2, f, 2*rho*harm)) == 0
            if d == 2:
                t, x = sp.symbols("t x")
                bulk = shifted_mean(k1,k2,f,x)
                translated = shifted_mean(k1/(1+t*k1), k2/(1+t*k2), f, x/(1-t*x))
                assert sp.cancel(translated-bulk/(1+t*bulk)) == 0

            for active, matrix, p, z_edge in (
                ((k1, m+delta), (k2, m), f, 0),
                ((k2, m), (k1, m+delta), 1-f, 1),
            ):
                bulk, shear = matrix_pair(d, matrix, active, p)
                assert bulk.subs(delta, 0) == k0
                assert bulk.diff(delta).subs(delta, 0) == slope*z_edge
                assert shear.diff(delta).subs(delta, 0) == f
                assert sp.cancel(shear.diff(delta, 2).subs(delta, 0)/2 + loss.subs(z,z_edge)) == 0

            k, p = k2, f
            first, second = 2/(d*(k+2*rho*m)), 2/(d*m)
            w = Q(d-1, count)
            mean = w*first+(1-w)*second
            variance = w*(1-w)*(first-second)**2
            assert mean == 1/(m+shear_shift(d, k, m))
            assert variance > 0
            def g(gamma):
                return m + p*delta/(1+(1-p)*delta*gamma)
            voigt = w*g(first)+(1-w)*g(second)
            reuss = 1/(w/g(first)+(1-w)/g(second))
            cubic = p*(1-p)**2*variance
            for trial in (voigt, reuss):
                divided_gap = sp.cancel((trial-g(mean))/delta**3)
                assert divided_gap.subs(delta, 0) == cubic
            for h in (Q(1, 10), Q(-1, 10), Q(1), Q(-3, 4)):
                phase1, phase2 = (k1, m+h), (k2, m)
                for t in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
                    bulk = shifted_mean(k1, k2, f, 2*rho*(m+t*h))
                    inside, outside = finite_example(d, phase1, phase2, f, bulk)
                    swap = finite_example(d, phase2, phase1, 1-f, bulk)
                    assert swap == (inside, outside)

        phase1, phase2, f = (Q(1), Q(11,10)), (Q(3), Q(1)), Q(2,5)
        bulk = shifted_mean(phase1[0], phase2[0], f, 2*rho*Q(21,20))
        inner, outer = finite_example(d, phase1, phase2, f, bulk)
        if d == 2:
            assert bulk == Q(177,95)
            assert inner == (Q(1368014,1317407), Q(6470475,6230996))
            displayed = tuple(map(Q, ("1.03840877","1.03841410","1.03843350","1.03843556")))
        else:
            assert bulk == Q(19,10)
            comparison = tuple(shifted_mean(phase1[1],phase2[1],f,y)
                               for y in opposite_comparison(Q(1,2)))
            assert comparison == (Q(6849848,6593623),Q(504589,485690))
            assert comparison[0] < outer[0] < outer[1] < comparison[1]
            displayed = tuple(map(Q, ("1.03886680","1.03887992","1.03888947","1.03889923")))
        assert displayed[0] <= outer[0] <= inner[0] <= displayed[1] < displayed[2]
        assert displayed[2] <= inner[1] <= outer[1] <= displayed[3]
        print(f"{d}D, oppositely ordered phases at bulk {bulk}: "
              f"outer [{float(outer[0]):.10f}, {float(outer[1]):.10f}], "
              f"attained [{float(inner[0]):.10f}, {float(inner[1]):.10f}].")
    verify_opposite_ordering()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_near_shear()
