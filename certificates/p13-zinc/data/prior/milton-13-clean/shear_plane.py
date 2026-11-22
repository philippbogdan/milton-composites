"""Rational bounds for the complete weak region (215) and exact-bulk finite bounds.

Use reference=[a,b], coupling_amplitude=s, and shear_marker=[v_parallel,v_perp]
in a basis of the selected shear plane with hydrostatic coupling along its first
axis. Optional fields are support=[alpha,beta], fraction_from_voigt, accuracy,
contrast=h, and plane="transverse" or "mixed". A curved_limit_target at a=4b
requests the realizing layers for (218). Rational strings are accepted.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations

from axis_texture import sqrt_interval


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def wave_matrices(a, b, s, marker):
    # Symmetric two-by-two matrices are stored as (11, 22, 12).
    v, w = marker
    xi = (2*b/(a+2*b), Q(1), Q(0))
    shear = []
    for k, m in zip((2, 1, -2), (Q(1, 3), Q(7, 6), Q(1))):
        p, t = 3*s+k*v, k*w
        shear.append(tuple(x/(15*(a+2*b))+m*y/(5*b)
                           for x, y in ((p*p, v*v), (t*t, w*w), (p*t, v*w))))
    return xi, shear


def disks_intersect(centers, offsets, radius):
    radii = [radius-offset for offset in offsets]
    if min(radii) < 0:
        return False
    squares = [r*r for r in radii]
    for x, y in centers:
        if all((x-u)**2+(y-v)**2 <= bound for (u, v), bound in zip(centers, squares)):
            return True
    for i, j in combinations(range(3), 2):
        x, y = centers[i]
        dx, dy = centers[j][0]-x, centers[j][1]-y
        length = dx*dx+dy*dy
        if not length or not (radii[i]-radii[j])**2 <= length <= (radii[i]+radii[j])**2:
            continue
        along = (squares[i]-squares[j]+length)/(2*length)
        height_squared = squares[i]/length-along*along
        k = 3-i-j
        rx, ry = x+along*dx-centers[k][0], y+along*dy-centers[k][1]
        excess = rx*rx+ry*ry+height_squared*length-squares[k]
        if excess <= 0 or excess**2 <= 4*height_squared*(dx*ry-dy*rx)**2:
            return True
    return False


def support_bounds(matrices, alpha, beta, tolerance):
    xi, shear = matrices
    centers, offsets = [], []
    for x, (v, w, cross) in zip(xi, shear):
        top, bottom = alpha*x+beta*v, beta*w
        centers.append(((top-bottom)/2, beta*cross))
        offsets.append((top+bottom)/2)
    low = max(offsets)
    if disks_intersect(centers, offsets, low):
        return 2*low, 2*low
    high = max(offset+abs(x)+abs(y) for offset, (x, y) in zip(offsets, centers))
    while 2*(high-low) > tolerance:
        mid = (low+high)/2
        if disks_intersect(centers, offsets, mid):
            high = mid
        else:
            low = mid
    return 2*low, 2*high


def vertical_support(matrices, x, sign, tolerance):
    """Enclose inf_alpha [H(alpha,sign)-alpha*x] using convexity and rational tests."""
    cap = sum(row[0]+row[1] for row in matrices[1])
    if not cap:
        return Q(0), Q(0)
    left, right = -2*cap/x, 2*cap/(1-x)
    error = tolerance/8
    upper = cap
    discarded = None

    def objective(slope):
        lo, hi = support_bounds(matrices, slope, sign, error)
        return lo-slope*x, hi-slope*x

    while right-left > tolerance/2:
        third = (right-left)/3
        p, q = left+third, right-third
        pl, pu = objective(p)
        ql, qu = objective(q)
        upper = min(upper, pu, qu)
        # On the discarded outer third, convexity gives a lower bound from the
        # middle secant, even if the rational support enclosures overlap.
        if pl+pu <= ql+qu:
            lower_outside = ql-max(0, pu-ql)
            right = q
        else:
            lower_outside = pl-max(0, qu-pl)
            left = p
        discarded = lower_outside if discarded is None else min(discarded, lower_outside)
    lo, hi = objective((left+right)/2)
    lower = lo-(right-left)/2
    return min(lower, discarded) if discarded is not None else lower, min(upper, hi)


def curved_section(b, marker, x, tolerance=Q(1, 10**6)):
    """Formula (218), retaining the scale of a possibly non-unit shear marker."""
    v, w = marker
    squared = dot(marker, marker)
    z = min(Q(1), 3*x, 3*(1-x)/2)
    high = 11*squared/(45*b)
    if z*squared >= v*v:
        power = (squared, squared)
    else:
        radicand = z*(1-z)
        left, right = sqrt_interval(radicand)
        while 4*abs(v*w)*(right-left) > 15*b*tolerance:
            mid = (left+right)/2
            if mid*mid < radicand:
                left = mid
            else:
                right = mid
        cross = left, right
        power = tuple(v*v*z+w*w*(1-z)+2*abs(v*w)*t for t in cross)
    return (high-2*power[1]/(15*b), high-2*power[0]/(15*b)), (high, high)


def separated_section(a, b, marker, x, tolerance):
    """Both three-matrix endpoints at any reference ratio, equation (238)."""
    theta = 2*b/(a+2*b)
    _, rows = wave_matrices(a, b, 0, (1, 0))
    y = [row[0] for row in rows]
    v, w = marker
    square = dot(marker, marker)

    def power(z):
        if z*square >= v*v:
            return square, square
        lo, hi = sqrt_interval(z*(1-z))
        while 2*abs(v*w)*max(y)*(hi-lo) > tolerance:
            mid = (lo+hi)/2
            if mid*mid < z*(1-z):
                lo = mid
            else:
                hi = mid
        base = v*v*z+w*w*(1-z)
        return base+2*abs(v*w)*lo, base+2*abs(v*w)*hi

    side = 2 if x*square < theta*v*v else 1 if (1-x)*square < (1-theta)*v*v else 0
    if side:
        low_p, high_p = power(x/theta if side == 2 else (1-x)/(1-theta))
        low = tuple(y[side]*square-(y[side]-y[0])*p for p in (high_p, low_p))
    else:
        low = (y[0]*square,)*2
    high = tuple(min(y[1:])*square+abs(y[1]-y[2])*p for p in power(x if a >= 4*b else 1-x))
    return low, high


def curved_construction(b, marker, x, target, plane):
    """Exact membership in (218), followed by floating-point spatial layer directions."""
    import numpy as np

    v, w = marker
    squared = dot(marker, marker)
    power = (11*squared/(45*b)-target)*15*b/2
    z = min(Q(1), 3*x, 3*(1-x)/2)
    if not 0 <= power <= squared:
        return {"attainable": False}
    if z*squared < v*v:
        excess = power-v*v*z-w*w*(1-z)
        if excess > 0 and excess**2 > 4*v*v*w*w*z*(1-z):
            return {"attainable": False}
    if not power:
        axis = np.array([1., 0.])
        kept = 0.
    else:
        if z*squared >= v*v:
            axis = np.array(marker, dtype=float)/np.sqrt(float(squared))
        else:
            axis = np.array([np.sign(float(v))*np.sqrt(float(z)),
                             (1 if w >= 0 else -1)*np.sqrt(float(1-z))])
        kept = min(1., float(power)/float(np.dot(axis, np.array(marker, dtype=float)))**2)
    r = kept*axis[0]**2
    mix = np.clip((float(x)-r/3)/(1-r), 0., 1.) if r < 1 else 0.
    perpendicular = np.array([-axis[1], axis[0]])
    ex, ey, ez = np.eye(3)

    def shear(a, b):
        return (np.outer(a, b)+np.outer(b, a))/np.sqrt(2)

    basis = ([(np.outer(ex, ex)-np.outer(ey, ey))/np.sqrt(2), shear(ex, ey)]
             if plane == "transverse" else [shear(ex, ez), shear(ey, ez)])
    layers = []
    for direction, residual in ((axis, kept), (perpendicular, 0.)):
        marker_matrix = direction[0]*basis[0]+direction[1]*basis[1]
        _, frame = np.linalg.eigh(marker_matrix)
        if plane == "mixed":
            turn_axis = [*direction, 0.]
        else:
            phi = (np.arctan2(direction[1], direction[0])+np.pi/2)/2
            turn_axis = [np.cos(phi), np.sin(phi), 0.]
        remaining = 1.
        for order, share in ((1, mix), (2, 1-mix)):
            amount = (1-residual)*share
            if amount <= 0:
                continue
            ratio = np.clip(amount/remaining, 0., 1.)
            f = ratio/(2*(1+np.sqrt(1-ratio)))
            normal = (frame[:, 0]+frame[:, 2])/np.sqrt(2) if order == 1 else frame[:, 1]
            layers.append({"order": order, "half_turn_axis": turn_axis, "normal": normal.tolist(),
                           "rotated_copy_fraction": float(f)})
            remaining = max(residual, remaining-amount)
    a0 = kept*np.outer(axis, axis)
    rest = np.eye(2)-a0
    result = {"attainable": True, "order_gram_matrices": [a0.tolist(), (mix*rest).tolist(),
                                                          ((1-mix)*rest).tolist()],
              "successive_reflection_layers": layers}
    if kept > 0:
        _, frame = np.linalg.eigh(axis[0]*basis[0]+axis[1]*basis[1])
        cycle = np.eye(3)[[1, 2, 0]]
        result["final_two_level_stack"] = {
            "branch_copy_rotations": [(frame @ rot @ frame.T).tolist() for rot in (cycle, cycle.T)],
            "rotated_fraction_in_each_branch": "2/3",
            "branch_normals": [frame[:, i].tolist() for i in (2, 0)],
            "coarse_normal": frame[:, 1].tolist(), "second_branch_fraction": "1/2"}
    return result


def weak_section(a, b, s, marker, matrices, x, tolerance):
    xi, shear = matrices
    if not marker[1]:
        values = []
        for i, j in combinations(range(3), 2):
            if min(xi[i], xi[j]) <= x <= max(xi[i], xi[j]):
                f = (x-xi[i])/(xi[j]-xi[i])
                values.append((1-f)*shear[i][0]+f*shear[j][0])
        return (min(values),)*2, (max(values),)*2
    if not s and not marker[0]:
        values = [row[1] for row in shear]
        return (min(values),)*2, (max(values),)*2
    if not s:
        return separated_section(a, b, marker, x, tolerance)
    if x in (0, 1):
        row = matrices[1][2 if x == 0 else 1]
        free = [w for _, w, _ in matrices[1]]
        low, high = row[0]+min(free), row[0]+max(free)
        return (low, low), (high, high)
    low = vertical_support(matrices, x, -1, tolerance)
    high = vertical_support(matrices, x, 1, tolerance)
    return (-low[1], -low[0]), high


def finite_comparison(a, b, s, marker, h, plane, x):
    """Schur complement and rigorous order comparisons for either shear plane."""
    squared = dot(marker, marker)
    parallel = marker[0]**2/squared if squared else Q(0)
    g = 2*h*h*squared/3
    other = h*h*squared/2 if plane == "mixed" else Q(0)
    if b*b <= g:
        raise ValueError("the deviatoric stiffness must be positive definite")
    d = parallel*b/(b*b-g)+(1-parallel)*b/(b*b-other)
    norm_r = (parallel*(b*b+g)/(b*b-g)**2
              +(1-parallel)*(b*b+other)/(b*b-other)**2)
    width = 3*h*h*s*s*d
    if width >= a:
        raise ValueError("the coupled crystal must be positive definite")
    coupling_square, shear_square = width/a, g/(b*b)
    upper = (1+sqrt_interval(shear_square)[1])*(1+sqrt_interval(coupling_square)[1])
    lower = (1-shear_square)*(1-coupling_square)/upper
    floor = min(a, b)
    norm_dev = sqrt_interval(2*squared/3)[1]
    norm_f = (norm_dev+sqrt_interval(2*squared/3+12*s*s)[1])/2
    perturbation = abs(h)*norm_f/floor
    lower, upper = max(1-perturbation, lower), min(1+perturbation, upper)
    contrast = (upper/lower)*max(a, b)/floor
    correction = contrast**2*(1-lower**2/upper)/lower if x not in (0, 1) else 0
    steering = 0
    if x > Q(1, 2):
        sine = sqrt_interval(max(Q(0), 1-d*d/norm_r))[1]
        steering = min(Q(9), 288*sine)
    error = (norm_f**2/floor)*(max(1/lower-1, 1-1/upper)+correction+steering)
    drop_error = (norm_f+norm_dev)*sqrt_interval(3*s*s)[1]/floor
    return (a-width)/3, a/3, (a-x*width)/3, error, drop_error


def outward(bounds, step):
    low, high = bounds
    return [str((low//step)*step), str(-((-high)//step)*step)]


def evaluate(problem):
    a, b = map(Q, problem["reference"])
    marker = tuple(map(Q, problem["shear_marker"]))
    s = Q(problem["coupling_amplitude"])
    accuracy = Q(problem.get("accuracy", "1/100000"))
    plane = problem.get("plane", "transverse")
    if min(a, b, accuracy) <= 0 or len(marker) != 2 or plane not in ("transverse", "mixed"):
        raise ValueError("use positive reference and accuracy, a two-vector marker, and a supported plane")
    matrices = wave_matrices(a, b, s, marker)
    result = {}
    for x, name in ((0, "voigt"), (1, "reuss")):
        ends = weak_section(a, b, s, marker, matrices, Q(x), accuracy)
        result[f"weak_shear_deficit_at_{name}"] = [str(ends[0][0]), str(ends[1][1])]
    if "support" in problem:
        alpha, beta = map(Q, problem["support"])
        result["weak_support_between"] = outward(support_bounds(matrices, alpha, beta, accuracy/8), accuracy/4)
    if "contrast" in problem or "fraction_from_voigt" in problem or "curved_limit_target" in problem:
        x = Q(problem.get("fraction_from_voigt", "1/2"))
        if not 0 <= x <= 1:
            raise ValueError("fraction_from_voigt must be in [0,1]")
        result["fraction_from_voigt"] = str(x)
        low, high = weak_section(a, b, s, marker, matrices, x, accuracy/2)
        result["weak_lower_endpoint_between"] = outward(low, accuracy/4)
        result["weak_upper_endpoint_between"] = outward(high, accuracy/4)
        if "curved_limit_target" in problem:
            if a != 4*b:
                raise ValueError("curved_limit_target uses the family a=4b in (218)")
            result["curved_limit_construction"] = curved_construction(
                b, marker, x, Q(problem["curved_limit_target"]), plane)
        if "contrast" in problem:
            h = Q(problem["contrast"])
            if not h or not s:
                raise ValueError("finite fractional-bulk bounds require nonzero contrast and coupling")
            kl, ku, k, error, drop = finite_comparison(a, b, s, marker, h, plane, x)
            result["physical_hill_bulk_interval"] = [str(kl), str(ku)]
            result["prescribed_physical_bulk"] = str(k)
            ll, lu, hl, hu = low[0]-error, low[1]+error, high[0]-error, high[1]+error
            if a == 4*b:
                base_lo, base_hi = curved_section(b, marker, x, accuracy/2)
                total = error+drop
                ll, lu = max(ll, base_lo[0]-total), min(lu, base_lo[1]+total)
                hl, hu = max(hl, base_hi[0]-total), min(hu, base_hi[1]+total)
            ll = max(Q(0), ll)
            result["finite_scaled_outer_interval"] = outward((ll, hu), accuracy/4)
            # Round inward in scaled units before converting to the narrow physical interval.
            lu, hl = -((-lu)//(accuracy/4))*(accuracy/4), (hl//(accuracy/4))*(accuracy/4)
            result["finite_scaled_included_interval"] = [str(lu), str(hl)] if lu <= hl else []
            result["finite_included_physical_shear_interval"] = (
                [str((b-h*h*hl)/2), str((b-h*h*lu)/2)] if lu <= hl else [])
    return result


def check_examples():
    curved = {"reference": [4, 1], "coupling_amplitude": 0,
              "shear_marker": ["3/5", "4/5"], "fraction_from_voigt": "1/30"}
    a, b, x = Q(4), Q(1), Q(1, 30)
    marker = (Q(3, 5), Q(4, 5))
    low, high = curved_section(b, marker, x)
    if low != (Q(28, 225),)*2 or high != (Q(11, 45),)*2:
        raise ArithmeticError("wrong exact curved section")
    matrices = wave_matrices(a, b, Q(0), marker)
    for sign, exact in ((1, high[0]), (-1, -low[0])):
        left, right = vertical_support(matrices, x, sign, Q(1, 10000))
        if not left <= exact <= right or right-left > Q(1, 10000):
            raise ArithmeticError("the rational disk solver missed the elementary solution")
    triple = wave_matrices(Q(1), Q(1), Q(1, 4), marker)
    left, right = support_bounds(triple, Q(13, 400), -1, Q(1, 10**10))
    exact = tuple(-Q(424321, 1813500)+Q(847, 604500)*r for r in sqrt_interval(Q(1785)))
    if not left <= exact[0] <= exact[1] <= right:
        raise ArithmeticError("the support requiring all three disks failed")
    for plane in ("mixed", "transverse"):
        target = Q(1, 6)
        construction = curved_construction(b, marker, x, target, plane)
        if not construction["attainable"] or not construction.get("final_two_level_stack"):
            raise ArithmeticError("the finite wave preparation was not constructed")
        xout = yout = 0.
        for gram, xi, (u, w, cross) in zip(construction["order_gram_matrices"], *matrices):
            xout += float(xi)*gram[0][0]
            yout += float(u)*gram[0][0]+2*float(cross)*gram[0][1]+float(w)*gram[1][1]
        if max(abs(xout-float(x)), abs(yout-float(target))) > 1e-12:
            raise ArithmeticError("the constructed wave energies missed the requested pair")
    planar = dict(curved, coupling_amplitude="1/10000", contrast="1/10000", accuracy="1/10000")
    result = evaluate(planar)
    inner = list(map(Q, result["finite_scaled_included_interval"]))
    if len(inner) != 2 or not inner[0] <= Q(13, 100) < Q(119, 500) <= inner[1]:
        raise ArithmeticError("finite exact-bulk example failed")
    return result


if __name__ == "__main__":
    try:
        out = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Q))
        print(json.dumps(out, indent=2))
    except (ValueError, TypeError, KeyError, ArithmeticError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
