"""Necessary rational spatial shear shifts for prescribed positive phase data."""

from fractions import Fraction as F

from spatial_translation_certificate import EXAMPLES, SAME_FIELD_EXAMPLES


def upper_quadratic_ratio(parts, lo, hi, depth=20):
    """Enclose the maximum of a quadratic divided by a positive affine function."""
    left, dl = parts(lo)
    right, dr = parts(hi)
    middle = (lo+hi)/2
    raw, dm = parts(middle)
    # The three numerator/denominator Bernstein coefficient ratios enclose the
    # rational curve. Only an interior maximum can require subdivision.
    peak = (2*raw-(left+right)/2)/dm
    endpoint = max(left/dl, right/dr)
    if peak <= endpoint or lo == hi:
        return endpoint
    if not depth:
        return peak
    return max(upper_quadratic_ratio(parts, lo, middle, depth-1),
               upper_quadratic_ratio(parts, middle, hi, depth-1))


def three_point(k, m, l, n, x):
    """The low-shear phase is (k,m) and the high-shear phase is (l,n)."""
    u = 3*x/4
    lo, hi = (u-m)/(n-m), n*(u-m)/(u*(n-m))

    def upper(z):
        p, t = (1-z)*k+z*l, (1-z)*m+z*n
        return 8*n*(6*p+7*t)+15*p*t, 2*(21*p+2*t+40*n)

    def inverse_lower(z):
        p, q = (1-z)/k+z/l, (1-z)/m+z/n
        return 2*((21*q+2*p)/m+40*q*p), 8*(6*q+7*p)+15/m

    return 1/upper_quadratic_ratio(inverse_lower, lo, hi), upper_quadratic_ratio(upper, lo, hi)


def apply_templates(phases, x, low, high):
    families = ((((2, 1), (1, 2)), 10**7, EXAMPLES),
                (((1, F(11, 10)), (3, 1)), 10**9, SAME_FIELD_EXAMPLES))
    for reference, denominator, examples in families:
        for match in (reference, reference[::-1]):
            ratios = [a/b for phase, ref in zip(phases, match) for a, b in zip(phase, ref)]
            strain, stress = min(ratios), 1/max(ratios)
            for test, (_, nums) in examples.items():
                first_strain, rest_strain = test in ("U", "E"), test in ("L", "E")
                first = strain if first_strain else stress
                rest = strain if rest_strain else stress
                # The full Dev-to-Dev norm on the invariant mean is q^2/5.
                s00, s01 = F(nums[0], denominator), F(nums[1], denominator)
                s11 = F(5*nums[2]+nums[11], 5*denominator)
                dx = x if first_strain else 1/(9*x)
                z = rest*(first*s01*s01/(dx+first*s00)-s11)
                if rest_strain:
                    low = max(low, 5*z/2)
                elif z > 0:
                    high = min(high, 1/(10*z))
    return low, high


def rational_outward(value, unit, lower):
    import sympy as sp
    if value.is_Rational:
        return F(int(value.p), int(value.q))
    scaled = 10**14*value/sp.Rational(unit)
    rounded = sp.floor(scaled) if lower else sp.ceiling(scaled)
    return unit*int(rounded)/10**14


def spatial_shift_comparison(phase1, phase2, bulk_shift):
    """Bounds from the three-point comparison and the certified spatial tests."""
    a, b = sorted([tuple(map(F, phase1)), tuple(map(F, phase2))], key=lambda phase: phase[1])
    k, m = a
    l, n = b
    x = F(bulk_shift)
    if min(*a, *b) <= 0 or k == l or m == n or not 4*m/3 <= x <= 4*n/3:
        raise ValueError("Require distinct positive phase moduli and a shift in the sharp bulk range")
    low, high = three_point(k, m, l, n, x)
    low, high = apply_templates((a, b), x, low, high)
    if k < l:
        from verify_envelope import ordered_shear_bounds
        lo, hi = ordered_shear_bounds(b, a, x)
        low = max(low, rational_outward(lo, m, True))
        high = min(high, rational_outward(hi, m, False))
    return low, high


def spatial_shear_interval(phase1, phase2, fraction1, bulk_shift):
    """Intersect the shift, variance and five-strain bounds at the prescribed bulk."""
    from finite_staircase_sections import shear_shift, shifted
    from verify_near_shear import shear_quotient_lower

    (k, m), (l, n) = tuple(map(F, phase1)), tuple(map(F, phase2))
    f, bulk_shift = F(fraction1), F(bulk_shift)
    if m > n:
        (k, m), (l, n), f = (l, n), (k, m), 1-f
    low, high = [shifted(f, m, n, y) for y in spatial_shift_comparison(phase1, phase2, bulk_shift)]
    u = 3*bulk_shift/4
    lo, hi = (u-m)/(n-m), n*(u-m)/(u*(n-m))
    if k > l:
        length = k+4*m/3
        denominator = (3*k+4*m)*(3*k+8*m)**2
        rho = m/(n-m)
        pressure_norm = (9*(3*k**2+30*k*m+56*m**2)+42*m*(3*k+4*m)*rho)/denominator
        tangential_gap = 3*m*(33*k+104*m)/denominator
        pressure_scale = 2*m/(length*(f*(3-k/length)/5+rho))
        quadratic = 1/(1/length+pressure_norm**2/tangential_gap)
        linear = F(0)
        contrast, threshold = k-l, 1/pressure_norm
        if contrast > threshold:
            # Interpolate the threshold estimate and a completed trace square.
            test = (length+contrast)/2
            quadratic *= (test-contrast)/(test-threshold)
            linear = (contrast-threshold)*test*length/((test-threshold)*(length-test))
        statistic = max(lo, min(hi, linear/(2*quadratic)))
        penalty = quadratic*statistic**2-linear*statistic
        matrix_shear = shifted(f, m, n, shear_shift(3, k, m))
        low = max(low, matrix_shear+pressure_scale**2*f*(1-f)*penalty/15)
    # Eq. (9) bounds the quotient for either sign of the shear contrast.
    forward = shear_quotient_lower(3, l, k, m, n-m, 1-f, (lo, hi))
    reverse = shear_quotient_lower(3, k, l, n, m-n, f, (1-hi, 1-lo))
    return max(low, F(m+(n-m)*forward)), min(high, F(n+(m-n)*reverse))
