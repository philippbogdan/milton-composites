"""Spatial shear bounds at maximum bulk using the same geometry at zero test shear."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

from spatial_cofactor_stress import axial_cost


# Matrix bulk in matrix shear units, mixed-cofactor amplitude, fourth-field allowance.
# The polynomial certificate is checked at half volume in verify_spatial_shear_probe.py.
HALF_TRIALS = (
    (F(1), F(-7), F(16)), (F(1), F(-8), F(18)), (F(1), F(-7), F(120)),
    (F(1, 10), F(-6), F(46)), (F(1, 10), F(-37, 5), F(55)),
    (F(1, 10), F(-22, 3), F(65)), (F(1, 10), F(-7), F(240)),
)

# These additional bulk ratios cover the planar/spatial comparison. Each row
# has a determinant certificate throughout the full core-fraction interval.
VOLUME_TRIALS = (HALF_TRIALS[0], HALF_TRIALS[1], HALF_TRIALS[3],
                 (F(26, 27), F(-7), F(16)), (F(11, 10), F(-15, 2), F(16)),
                 (F(6, 5), F(-15, 2), F(16)), (F(1), F(-42, 5), F(108, 5)))


def linear_shift_floor(k, f):
    shift = 15*k/(4+42*k)
    return (1-f)*shift/(f+shift)


@lru_cache(maxsize=512)
def reference_compliance(trial, f=F(1, 2)):
    """Return a,b such that inverse shear at the zero test is at most a-b*z."""
    k, r, allowance = trial
    p = 1-f
    mixed = 2+2/(3*k)
    lam = allowance-r*r
    average = F(0)
    for s, center, weight in ((F(1, 3), 0, p**3), (F(1, 2), -F(1, 12), 4*p*p*f/3),
                              (F(0), -F(1, 8), p*f*(2+f)/3)):
        def cost(y):
            cross, norm = axial_cost(s, y, f, k, F(1))
            defect = (64-80*s)*(y-center)**2/245
            return 2*r*mixed*cross+r*r*norm-lam*defect-r*r*F(8, 35)*y*y

        zero, plus, minus = (cost(F(y)) for y in (0, 1, -1))
        average += weight*(zero+(plus-minus)**2/(8*(2*zero-plus-minus)))
    fourth = 8*p*f/35
    base = 1/linear_shift_floor(k, f)
    cap = 7*(8+f)/72
    return (base+(average-lam*fourth*(1-cap)+allowance*fourth)/(5*p*p),
            allowance*fourth/(5*p*p))


def compliance_lines(k, f):
    """Affine bounds on zero-test compliance in matrix shear units."""
    p = 1-f
    norm = max(F(1), F(1, 3)+4/(9*k))*(F(2, 3)-4*p/45)
    weight = f*(2+2/(3*k))**2/(5*p*105**2*norm)
    lines = [(1/linear_shift_floor(k, f)-weight*(19*p)**2, weight*456*p)]
    trials = dict.fromkeys(VOLUME_TRIALS + (HALF_TRIALS if f == F(1, 2) else ()))
    for trial in trials:
        scale = min(F(1), k/trial[0])
        a, b = reference_compliance(trial, f)
        lines.append((a/scale, b/scale))
    return lines


def budget_pieces(lines, cap, threshold):
    """Tightest affine budget on each possible range of the fourth statistic."""
    # Jensen requires a-b*z >= threshold for every attainable z.
    for a, b in lines:
        if b > 0:
            cap = min(cap, (a-threshold)/b)
    if cap <= 0:
        raise ArithmeticError("A positive-statistic cubic edge laminate must be feasible.")
    cuts = {F(0), cap}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d:
            crossing = (a-c)/(b-d)
            if 0 < crossing < cap:
                cuts.add(crossing)
    cuts = sorted(cuts)
    pieces = []
    for left, right in zip(cuts, cuts[1:]):
        mid = (left+right)/2
        line = min(lines, key=lambda pair: pair[0]-pair[1]*mid)
        if pieces and pieces[-1][2] == line:
            pieces[-1] = (pieces[-1][0], right, line)
        else:
            pieces.append((left, right, line))
    return pieces


def positive_quadratic(left, mid, right):
    """Check nonnegativity on a segment from values at both ends and its midpoint."""
    if left < 0 or right < 0:
        return False
    quadratic = 2*(left+right-2*mid)
    linear = right-left-quadratic
    return quadratic <= 0 or not -2*quadratic < linear < 0 or 4*quadratic*left >= linear**2


def spectral_test_data(k, n, f, lines):
    from finite_staircase_sections import moment_data

    h, variance, _, _, _ = moment_data(k, F(1), f, F(1), 3)
    u, t = 1-h, n/(1-n)
    pieces = budget_pieces(lines, 7*(8+f)/72, u/(u-f))
    # Each pair is the numerator and positive denominator of the Gaussian lower bound.
    # Both are quadratic in z after multiplying by f*(a-b*z).
    samples = []
    for left, right, (a, b) in pieces:
        triple = []
        for z in (left, (left+right)/2, right):
            compliance = a-b*z
            budget_gap = (u-f)*compliance-u
            v = variance*z
            denominator = t*(t+u)*budget_gap+(f*compliance+t*(compliance-1))*v
            numerator = denominator-f*(t*budget_gap+(compliance-1)*v)
            triple.append((numerator, denominator))
        samples.append(triple)
    return samples


@lru_cache(maxsize=256)
def probe_floor(bulk, shear, core_shear, core_fraction):
    """Unrestricted floor for 0 < core shear < matrix shear at the matrix bulk."""
    k, m, n, f = map(F, (bulk, shear, core_shear, core_fraction))
    if not (k > 0 and 0 < n < m and 0 < f < 1):
        raise ValueError("Require positive moduli, a softer core and an interior fraction.")
    lines = compliance_lines(k/m, f)
    samples = spectral_test_data(k/m, n/m, f, lines)
    # Interpolate the matrix-supported stress with uniform stress at finite core shear.
    shift = f/((1-f)*min(a for a, _ in lines)-1)
    lo = 1/(f/(n/m+shift)+(1-f)/(1+shift))-shift
    hi = F(1)
    for _ in range(44):
        mid = (lo+hi)/2
        if all(positive_quadratic(*(num-mid*den for num, den in triple)) for triple in samples):
            lo = mid
        else:
            hi = mid
    return m*lo
