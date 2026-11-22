"""Sharp two-marker shear boundaries, cofactor estimates, and common Hill-bulk laminates.

Run with JSON on stdin as described in TWO_MARKER_REGION.md. Bounds use exact
real algebraic numbers. Only the optional spatial layer coordinates use NumPy.
"""

import json
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from attainable import BASIS, E, kelvin_rotation, laminate
from energy_bounds import crystal_matrices
from shear_plane import wave_matrices


def rational(value):
    return sp.Rational(Fraction(value))


def spatial(value):
    matrix = sp.Matrix([[rational(x) for x in row] for row in value])
    if matrix.shape != (3, 3) or matrix != matrix.T or sp.trace(matrix) != 0:
        raise ValueError("each spatial marker must be symmetric, traceless and 3 by 3")
    return matrix


def dot(a, b):
    return sp.expand(sp.trace(a*b))


def unit(a):
    length = sp.sqrt(dot(a, a))
    return a/length if length else a


def as_float(matrix):
    return np.array(matrix.evalf(), dtype=float)


def half_turn(axis):
    return 2*np.outer(axis, axis)-np.eye(3)


def marker_layers(first, second, orders):
    """Return a common texture for two unit (or zero) spatial markers."""
    a, b = first.copy(), second.copy()
    stages = []

    def add(axis, normal, fraction=0.5):
        nonlocal a, b
        axis = axis/np.linalg.norm(axis)
        normal = normal/np.linalg.norm(normal)
        rotation = half_turn(axis)
        a = (1-fraction)*a+fraction*rotation@a@rotation.T
        b = (1-fraction)*b+fraction*rotation@b@rotation.T
        stages.append({"half_turn_axis": axis.tolist(), "normal": normal.tolist(), "fraction": fraction})

    frame = np.linalg.eigh(a)[1]
    for i in range(2):
        n = frame[:, i]
        transverse = np.cross(n, b@n)
        normal = transverse if orders[1] == 2 and np.linalg.norm(transverse) > 5e-15 else n
        add(n, normal)

    if orders[0] == orders[1]:
        for i, j, f in ((0, 1, 0.5), (1, 2, 2/3), (0, 1, 0.5)):
            axis = frame[:, i]+frame[:, j]
            add(axis, axis if orders[0] == 1 else frame[:, 3-i-j], f)
        return stages

    n = frame.sum(axis=1)/np.sqrt(3)
    mixed, transverse = a@n, np.cross(n, b@n)
    normal = mixed if np.linalg.norm(mixed) > 5e-15 else transverse
    add(n, normal if np.linalg.norm(normal) > 5e-15 else n)
    # In the common transverse plane, the two remaining means are orthogonal.
    tangent = np.column_stack(((frame[:, 0]-frame[:, 1])/np.sqrt(2),
                               (frame[:, 0]+frame[:, 1]-2*frame[:, 2])/np.sqrt(6)))
    use_first = np.linalg.norm(a) > 5e-15
    axes = tangent@np.linalg.eigh(tangent.T@(a if use_first else b)@tangent)[1]
    bisector = axes.sum(axis=1)/np.sqrt(2)
    add(axes[:, 0] if use_first else bisector, n)
    add(bisector, bisector)
    return stages


def effect_geometry(q, w, effect):
    values, frame = np.linalg.eigh(as_float(effect))
    low, high = np.clip(values, 0, 1)
    u, v = frame[:, 1]
    output = []
    for weight, orders, a, b in ((1-high, (2, 2), q, w),
                                  (high-low, (1, 2), u*q+v*w, -v*q+u*w),
                                  (low, (1, 1), q, w)):
        if weight > 0:
            output.append({"weight": float(weight), "layers": marker_layers(a, b, orders)})
    return output


def binary_edge(rows, x, sign):
    """Extremize the shear over 0 <= E <= I with E_11=x (equation 225)."""
    a, b = rows[1], rows[2]
    d, cross = sign*(a[1]-b[1]), sign*(a[2]-b[2])
    candidates = [sp.S.Zero, 1-x, sp.S.One]
    if d < 0:
        root = cross**2*x/d**2
        if root < 1-x:
            candidates.append(root)
    if d > 0:
        root = 1-cross**2*(1-x)/d**2
        if root > 1-x:
            candidates.append(root)
    options = []
    for u in candidates:
        off = sp.sign(cross)*sp.sqrt(min(x*u, (1-x)*(1-u)))
        y = b[0]+b[1]+x*(a[0]-b[0])+u*(a[1]-b[1])+2*off*(a[2]-b[2])
        options.append((sp.simplify(y), sp.Matrix([[x, off], [off, u]])))
    return max(options, key=lambda choice: sign*choice[0])


def projector_contacts(rows, weights, x, q, w):
    """Certify two active orders by the two-by-two dual at a prescribed bulk."""
    qq = sp.diag(1, 0)
    matrices = [sp.Matrix([[a, c], [c, b]]) for a, b, c in rows]
    contacts = []
    for i, j in ((0, 2), (0, 1), (1, 2)):
        z = (x-weights[j])/(weights[i]-weights[j])
        if not 0 < z < 1:
            continue
        for sign in (1, -1):
            p = sp.Matrix([sp.sqrt(z), sign*sp.sqrt(1-z)])
            r = sp.Matrix([-p[1], p[0]])
            if (i, j) == (0, 1):
                first, second = p[0]*q+p[1]*w, r[0]*q+r[1]*w
                if sp.simplify(dot(second, first*first)) != 0:
                    continue
            shift = -p.dot((matrices[i]-matrices[j])*r)/((weights[i]-weights[j])*p[0]*r[0])
            loads = [m+shift*u*qq for m, u in zip(matrices, weights)]
            delta = loads[i]-loads[j]
            first, second = sp.simplify(p.dot(delta*p)), sp.simplify(r.dot(delta*r))
            if first*second > 0:
                continue
            gap = (loads[3-i-j]-loads[j]-first*p*p.T).applyfunc(sp.simplify)
            if sp.simplify(gap.det()) < 0:
                continue
            y = sp.simplify(p.dot(matrices[i]*p)+r.dot(matrices[j]*r))
            for edge, polarity in (("smallest", 1), ("largest", -1)):
                if polarity*first <= 0 <= polarity*second and polarity*sp.trace(gap) >= 0:
                    contacts.append((edge, y, (i, j)))
    return contacts


def wave_bounds(a, b, s, q, v, x, check_contacts=False):
    parallel = dot(q, v)
    residual = v-parallel*q
    t = sp.sqrt(dot(residual, residual))
    w = unit(residual)
    weights, rows = wave_matrices(a, b, s, (parallel, t))
    _, unit_rows = wave_matrices(a, b, 0, (0, 1))
    ys = [row[1] for row in unit_rows]
    bin_low, low_effect = binary_edge(rows, x, -1)
    bin_high, high_effect = binary_edge(rows, x, 1)
    vv = dot(v, v)
    dev_norm = sp.sqrt(2*vv/3)
    norm = (dev_norm+sp.sqrt(dev_norm**2+12*s*s))/2
    drop = (dev_norm+norm)*sp.sqrt(3)*abs(s)/min(a, b)
    z = x if a >= 4*b else 1-x
    along = parallel**2
    power = vv if z*vv >= along else (abs(parallel)*sp.sqrt(z)+t*sp.sqrt(1-z))**2
    peak = min(ys[1:])*vv+abs(ys[1]-ys[2])*power
    theta = weights[0]
    first = theta*along/vv if vv else sp.S.Zero
    last = first+1-along/vv if vv else sp.S.One
    side = 2 if x < first else 1 if x > last else 0
    z_arc = x/theta if side == 2 else (1-x)/(1-theta) if side == 1 else sp.S.Zero
    probability = (sp.sqrt(z_arc)*abs(parallel)+sp.sqrt(1-z_arc)*t)**2
    relaxed_low = ys[side]*vv-(ys[side]-ys[0])*probability
    outer_low = max(0, relaxed_low-drop)
    outer_high = min(norm**2/min(a, b), peak+drop)
    inner_low, inner_high = bin_low, bin_high
    info = {"attainable_binary_deficit_interval": [str(bin_low), str(bin_high)]}
    if t and x <= theta:
        # Assign a projector to order zero and its complement to order two.
        z0 = x/theta
        off = sp.sqrt(z0*(1-z0))
        mean = z0*rows[0][0]+(1-z0)*rows[0][1]+(1-z0)*rows[2][0]+z0*rows[2][1]
        delta = 2*off*abs(rows[0][2]-rows[2][2])
        inner_low, inner_high = min(inner_low, mean-delta), max(inner_high, mean+delta)
    if not s:
        info["sharp_largest_limiting_deficit"] = str(sp.simplify(peak))
    if not t:
        values = []
        for i, j in ((0, 1), (1, 2), (2, 0)):
            if min(weights[i], weights[j]) <= x <= max(weights[i], weights[j]):
                f = (x-weights[j])/(weights[i]-weights[j])
                values.append(f*rows[i][0]+(1-f)*rows[j][0])
        outer_low = inner_low = min(values)
        outer_high = inner_high = max(values)
    if x in (0, 1):
        hydro = rows[1 if x == 1 else 2][0]
        invariant = dot(q, w*w)
        outer_high = inner_high = hydro+t*t*max(ys[1:])
        outside = 2*invariant**2/3 if x == 1 else sp.S.Zero
        if t and x == 1 and sp.simplify(w.det()) == 0:
            null_projector = sp.eye(3)-2*w*w
            axis_value = dot(q, null_projector)
            if (q*null_projector-axis_value*null_projector).applyfunc(sp.simplify).is_zero_matrix:
                inner_low = min(inner_low, hydro+t*t*(3*ys[0]+ys[2])/4)
                if sp.simplify(6*axis_value**2-1) >= 0:
                    outside = max(outside, sp.Rational(1, 4))
        outer_low = hydro+t*t*(ys[0]+outside*(min(ys[1:])-ys[0]))
        if not invariant or x == 0:
            inner_low = outer_low
        info["sharp_largest_limiting_deficit"] = str(sp.simplify(outer_high))
        if x == 1:
            info["perpendicular_variance_fraction_forced_outside_order_zero"] = str(sp.simplify(outside))
    if not s and vv:
        u = v/sp.sqrt(vv)
        residual_q = q-(parallel/sp.sqrt(vv))*u
        cubic = sp.simplify(dot(residual_q, u*u))
        cap = last-3*(1-theta)*cubic**2
        nu = dot(u, u*u)
        diagonal_remainder = sp.simplify(sp.Rational(1, 6)-nu**2)
        plateau_end = last
        if cubic:
            diagonal_variance = cubic**2/diagonal_remainder
            step = 4*diagonal_remainder/3
            gain = (cubic/diagonal_remainder)**2*(
                step*(1-2*step)/6+3*theta*nu**2*step/(2-3*step))
            if not nu:
                gain = max(gain, 3*diagonal_variance/8)
            plateau_end = sp.simplify(last-diagonal_variance+gain)
        info["bulk_fraction_bounds_at_global_maximum_shear"] = [str(sp.simplify(first)), str(sp.simplify(cap))]
        info["included_bulk_fractions_at_global_maximum_shear"] = [str(sp.simplify(first)), str(sp.simplify(plateau_end))]
        info["maximum_shear_bulk_interval_certified_exact"] = bool(cubic == 0)
        if not parallel:
            info["full_limiting_rectangle"] = bool(cubic == 0)
        if x <= first or first <= x <= plateau_end:
            inner_low = outer_low = relaxed_low
        if along and t and side:
            directed = sp.sign(parallel)*q
            p = sp.sqrt(z_arc)*directed+sp.sqrt(1-z_arc)*w
            r = -sp.sqrt(1-z_arc)*directed+sp.sqrt(z_arc)*w
            test = sp.simplify(dot(r, p*p))
            info["arc_cubic_invariant"] = str(test)
            info["three_matrix_arc_attained"] = bool(side == 2 or test == 0)
            if info["three_matrix_arc_attained"]:
                inner_low = outer_low = relaxed_low
            if last < x < 1 and test and a == 4*b:
                vp = (abs(parallel)*sp.sqrt(z_arc)+t*sp.sqrt(1-z_arc))/sp.sqrt(vv)
                vr = (-abs(parallel)*sp.sqrt(1-z_arc)+t*sp.sqrt(z_arc))/sp.sqrt(vv)
                d = -vp*vr/sp.sqrt(z_arc*(1-z_arc))
                alpha = d/(1-theta)
                plus, minus = vp**2-d*z_arc, d*(1-z_arc)-vr**2
                gap_weight = min(plus, minus, alpha*plus*(1-z_arc)/(alpha+plus))
                gap = sp.simplify(gap_weight*test**2/(10**12+sp.Rational(3, 2)))
                info["excluded_order_zero_fraction_gap_at_least"] = str(gap)
                outer_low = max(outer_low, relaxed_low+(ys[1]-ys[0])*vv*gap)
    if check_contacts and s and t and 0 < x < 1:
        for edge, y, orders in projector_contacts(rows, weights, x, q, w):
            if edge == "smallest":
                outer_low = inner_low = y
            else:
                outer_high = inner_high = y
            info[f"sharp_{edge}_limiting_deficit"] = str(y)
            info[f"orders_at_{edge}_deficit"] = list(orders)
    if sp.simplify(inner_low-outer_low) == 0:
        info["sharp_smallest_limiting_deficit"] = str(sp.simplify(outer_low))
    bounds = tuple(map(sp.simplify, (outer_low, inner_low, inner_high, outer_high)))
    info["all_limiting_deficits_between"] = [str(bounds[0]), str(bounds[3])]
    info["included_limiting_deficit_interval"] = [str(bounds[1]), str(bounds[2])]
    return info, bounds, (low_effect, high_effect), w, norm, ys


def solve_deviatoric(q, v, b, h):
    # A rational spatial basis avoids an irrational Kelvin normalization.
    basis = [sp.diag(1, 0, -1), sp.diag(0, 1, -1)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        m = sp.zeros(3)
        m[i, j] = m[j, i] = 1
        basis.append(m)

    def coordinates(m):
        return sp.Matrix([m[0, 0], m[1, 1], m[0, 1], m[0, 2], m[1, 2]])

    columns = []
    for m in basis:
        image = v*m+m*v
        columns.append(coordinates(b*m+h*(image-sp.trace(image)*sp.eye(3)/3)))
    coeff = sp.Matrix.hstack(*columns).inv()*coordinates(q)
    return sum((f*m for f, m in zip(coeff, basis)), sp.zeros(3))


def finite_slice(a, b, s, q, v, x, h, norm, ys, bounds, accuracy):
    g = 2*h*h*dot(v, v)/(3*b*b)
    if g >= 1:
        raise ValueError("the deviatoric stiffness must be positive definite")
    r = solve_deviatoric(q, v, b, h)
    d = dot(q, r)
    width = 3*h*h*s*s*d
    beta = width/a
    if beta >= 1:
        raise ValueError("the coupled stiffness must be positive definite")
    floor = min(a, b)
    block_upper = (1+sp.sqrt(g))*(1+sp.sqrt(beta))
    perturbation = abs(h)*norm/floor
    l = max(1-perturbation, (1-g)*(1-beta)/block_upper)
    u = min(1+perturbation, block_upper)
    contrast = u*max(a, b)/(l*floor)
    error_factor = max(1/l-1, 1-1/u)
    if width:
        if x not in (0, 1):
            error_factor += contrast**2*(1-l*l/u)/l
        if x > sp.S.Half:
            sine = sp.sqrt(sp.simplify(1-d*d/dot(r, r)))
            error_factor += min(9, 288*sine)
    else:
        bounds = (min(ys)*dot(v, v),)*2+(max(ys)*dot(v, v),)*2
    error = norm**2*error_factor/floor
    down = lambda value: accuracy*sp.floor(value/accuracy)
    up = lambda value: accuracy*sp.ceiling(value/accuracy)
    yl, il, ih, yh = bounds
    outer = [max(0, down(yl-error)), up(yh+error)]
    inside = [up(il+error), down(ih-error)]
    physical = lambda values: [str(sp.factor((b-h*h*y)/2)) for y in reversed(values)]
    return {"physical_hill_bulk_interval": [str(sp.factor((a-width)/3)), str(a/3)],
            "prescribed_physical_bulk": str(sp.factor((a-x*width)/3)),
            "scaled_endpoint_error_upper": str(up(error)),
            "all_physical_shears_between": physical(outer),
            "included_physical_shear_interval": physical(inside) if inside[0] <= inside[1] or not h else []}


def joint_hill(problem):
    _, inv = crystal_matrices({"stiffness": problem["reuss_stiffness"]})
    stiff, _ = crystal_matrices({"stiffness": problem["voigt_stiffness"]})
    trace = sp.Matrix([1, 1, 1, 0, 0, 0])
    left, right = [sp.Matrix(mat.tolist())*trace for mat in (inv, stiff)]
    ar, av = trace.dot(left)/3, trace.dot(right)/3
    left, right = left-ar*trace, right-av*trace
    cross = sp.simplify(left.dot(right)/3)
    out = {"reuss_bulk": str(1/(3*ar)), "voigt_bulk": str(av/3),
           "hydrostatic_marker_inner_product": str(cross), "jointly_attainable": cross == 0}
    if not cross and problem.get("include_layers", False):
        a, b = [np.einsum("k,kij->ij", as_float(unit_vec).ravel(), BASIS) for unit_vec in
                [m/sp.sqrt(m.dot(m)) if m.dot(m) else m for m in (left, right)]]
        out["layers"] = marker_layers(a, b, (1, 2))
    return out


def evaluate(problem):
    if "reuss_stiffness" in problem or "voigt_stiffness" in problem:
        return joint_hill(problem)
    a, b = map(rational, problem["reference"])
    x = rational(problem.get("fraction_from_voigt", "1/2"))
    s = rational(problem.get("coupling_amplitude", 0))
    q, v = unit(spatial(problem["bulk_marker"])), spatial(problem["shear_marker"])
    if not dot(q, q) or min(a, b) <= 0 or not 0 <= x <= 1:
        raise ValueError("use a nonzero bulk marker, positive reference and bulk fraction in [0,1]")
    if "shear_norm" in problem:
        magnitude = rational(problem["shear_norm"])
        if magnitude < 0 or (magnitude and not dot(v, v)):
            raise ValueError("a positive shear_norm requires a nonzero marker, and shear_norm must be nonnegative")
        v = magnitude*unit(v)
    info, bounds, effects, w, norm, ys = wave_bounds(a, b, s, q, v, x, check_contacts=True)
    if problem.get("include_layers", False):
        parallel = dot(q, v)
        t = sp.sqrt(dot(v-parallel*q, v-parallel*q))
        theta = 2*b/(a+2*b)
        if t and (x == 0 or (not s and x*dot(v, v) <= theta*parallel**2)
                  or info.get("orders_at_smallest_deficit") == [0, 2]):
            from cyclic_hill import longitudinal_layers
            _, rows = wave_matrices(a, b, s, (parallel, t))
            z = x/theta
            off = -1 if rows[0][2] > rows[2][2] else 1
            first, second = sp.sqrt(z), off*sp.sqrt(1-z)
            info["layers_at_smallest_limiting_deficit"] = longitudinal_layers(first*q+second*w, -second*q+first*w)
        if not dot(w, w):
            trial = min((unit(sp.diag(1, -1, 0)), unit(sp.diag(1, 1, -2))),
                        key=lambda m: abs(dot(q, m)))
            w = unit(trial-dot(q, trial)*q)
        info["binary_endpoint_geometries"] = [effect_geometry(as_float(q), as_float(w), m) for m in effects]
    if "contrast" in problem:
        h = rational(problem["contrast"])
        tol = rational(problem.get("accuracy", "1/100000000"))
        if tol <= 0:
            raise ValueError("accuracy must be positive")
        info["finite_crystal"] = finite_slice(a, b, s, q, v, x, h, norm, ys, bounds, tol)
        if "shear" in problem:
            row = info["finite_crystal"]
            target = rational(problem["shear"])
            outer = list(map(sp.Rational, row["all_physical_shears_between"]))
            inside = list(map(sp.Rational, row["included_physical_shear_interval"]))
            row["pair_test"] = ("excluded" if not outer[0] <= target <= outer[1] else
                                "attained_or_approached" if inside and inside[0] <= target <= inside[1]
                                else "undecided_by_comparison")
    return info


def layer_grams(first, second, stages):
    markers = np.stack((first, second))
    grams = np.zeros((3, 2, 2))
    for step in stages:
        n, f = np.array(step["normal"]), step["fraction"]
        r = half_turn(np.array(step["half_turn_axis"]))
        jump = r@markers@r.T-markers
        axial = np.outer(n, n)-np.eye(3)/3
        order0 = 1.5*np.einsum("kij,ij->k", jump, axial)[:, None, None]*axial
        tangents = jump@n-(jump@n@n)[:, None]*n
        part = tangents[:, :, None]*n
        order1 = part+part.transpose(0, 2, 1)
        for j, pieces in enumerate((order0, order1, jump-order0-order1)):
            grams[j] += f*(1-f)*np.einsum("kij,lij->kl", pieces, pieces)
        markers += f*jump
    if np.linalg.norm(markers) > 2e-12:
        raise ArithmeticError("the laminate retained a nonzero marker mean")
    return grams


def check_joint_loads(a, b, stages, orders):
    # Test the same spatial layers at finite contrast using the full cell solve (G).
    ka, kb = [np.einsum("kij,ij->k", BASIS, m) for m in (a, b)]
    inputs = [(2+i/5)*np.eye(6)+0.43*(np.outer(E, k)+np.outer(k, E))+0.09*np.outer(k, k)
              for i, k in enumerate((ka, kb))]
    for i, (material, order) in enumerate(zip(inputs, orders)):
        stiffness = np.linalg.inv(material) if order == 1 else material
        for step in stages:
            r = kelvin_rotation(half_turn(np.array(step["half_turn_axis"])))
            stiffness = laminate(stiffness, r@stiffness@r.T, step["fraction"], np.array(step["normal"]))
        final = np.linalg.inv(stiffness) if order == 1 else stiffness
        if np.linalg.norm(final@E-(2+i/5)*E) > 2e-12:
            raise ArithmeticError("physical laminate lost its prescribed uniform hydrostatic loading")


def check_axial_jump(values, squared_step, pure):
    """Compare the isospectral jump, its wave orders and the residual means in (249)."""
    values = np.array(values)/np.linalg.norm(values)
    u = np.diag(values)
    step = np.sqrt(squared_step)
    n = np.sqrt([np.prod([1-step/(value-other) for j, other in enumerate(values) if j != i])/3
                 for i, value in enumerate(values)])
    jump = step*(np.eye(3)-3*np.outer(n, n))
    other = u-jump
    if not np.allclose(np.linalg.eigvalsh(other), values, atol=1e-12):
        raise ArithmeticError("the axial difference changed the eigenvalues of the shear marker")
    nu = sum(values**3)
    beta = 1/np.sqrt(1/6-nu**2)
    def marker(matrix):
        return beta*(matrix@matrix-np.eye(3)/3-nu*matrix)
    q, rotated = marker(u), marker(other)
    dq = q-rotated
    tangent = dq@n-(n@dq@n)*n
    order1 = tangent@tangent/2
    mean, qmean = (u+other)/2, (q+rotated)/2
    order0 = np.sum(dq*jump)**2/(4*np.sum(jump**2))+np.sum(mean*qmean)**2/np.sum(mean**2)
    if (abs(order1-beta**2*squared_step*(1-2*squared_step)/6) > 1e-11 or
            abs(order0-beta**2*nu**2*3*squared_step/(2-3*squared_step)) > 1e-11):
        raise ArithmeticError("the normal projections disagree with the additional plateau width")
    if pure:
        frame = np.linalg.eigh(mean)[1]
        diag = np.diag(frame.T@qmean@frame)
        off = np.sum(qmean**2)-diag@diag
        if not np.allclose([np.sum(mean**2), diag@diag, off+order1], [.5, 1/9, 1/3], atol=1e-12):
            raise ArithmeticError("the pure-shear iteration lost its normalized residual fractions")


def check_example():
    rng = np.random.default_rng(231)
    samples = []
    for _ in range(12):
        frames = []
        for _ in range(2):
            m = rng.normal(size=(3, 3))
            m = (m+m.T)/2-np.trace(m)*np.eye(3)/3
            frames.append(m/np.linalg.norm(m))
        samples.append(frames)
    axial = np.diag([1, 1, -2])/np.sqrt(6)
    shear = np.diag([1, -1, 0])/np.sqrt(2)
    check_axial_jump([-1., 0., 1.], 1/3, True)
    check_axial_jump([-3., -1., 4.], 1/12, False)
    samples.extend(((axial, shear), (shear, axial), (np.zeros((3, 3)), axial),
                    (shear, np.zeros((3, 3))), (shear, shear)))
    count = 0
    for first, second in samples:
        for orders in ((1, 2), (1, 1), (2, 2)):
            a, b = first, second.copy()
            if orders == (1, 2):
                b -= np.sum(a*b)*a
                b = b/np.linalg.norm(b) if np.linalg.norm(b) > 1e-14 else np.zeros_like(b)
            expected = np.zeros((3, 2, 2))
            for i, p in enumerate((a, b)):
                for j, q in enumerate((a, b)):
                    if orders[i] == orders[j]:
                        expected[orders[i], i, j] = np.sum(p*q)
            stages = marker_layers(a, b, orders)
            if not np.allclose(layer_grams(a, b, stages), expected, atol=2e-12, rtol=0):
                raise ArithmeticError("laminate did not realize its prescribed wave orders")
            check_joint_loads(a, b, stages, orders)
            count += 1

    # Reproduce the actual two endpoint effects, including a mixture of trees.
    example_q = sp.diag(1, 1, -2)/sp.sqrt(6)
    example_w = sp.diag(1, -1, 0)/sp.sqrt(2)
    v = (3*example_q+4*example_w)/5
    for a, x in ((1, sp.Rational(16, 25)), (6, sp.Rational(4, 25)), (4, sp.S.Half)):
        info, bounds, effects, w, _, _ = wave_bounds(a, sp.S.One, 0, example_q, v, x)
        if sp.simplify(bounds[2]-bounds[3]) != 0:
            raise ArithmeticError("binary maximum disagrees with the sharp curve")
        for effect in effects:
            qf, wf = as_float(example_q), as_float(w)
            trees = effect_geometry(qf, wf, effect)
            combined = np.zeros((3, 2, 2))
            for tree in trees:
                combined += tree["weight"]*layer_grams(qf, wf, tree["layers"])
            if not np.allclose(combined[1], as_float(effect), atol=5e-12, rtol=0):
                raise ArithmeticError("endpoint mixture lost its effect")

    # Match both Hill bulks before testing the common physical target in (231).
    h, s = sp.Rational(1, 10**6), sp.Rational(1, 3)
    q_plane = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]])/sp.sqrt(2)
    for x, expected in ((sp.Rational(5, 6), True), (sp.Rational(9, 10), False),
                        (sp.Rational(1, 12), True)):
        info = wave_bounds(4, sp.S.One, 0, example_q, v, x)[0]
        if info["three_matrix_arc_attained"] != expected:
            raise ArithmeticError("the curved-boundary contact test failed")
    rectangle = wave_bounds(2, sp.S.One, 0, q_plane, sp.diag(1, 2, -3), sp.S.Half)[0]
    if not rectangle["full_limiting_rectangle"] or rectangle["included_limiting_deficit_interval"] != rectangle["all_limiting_deficits_between"]:
        raise ArithmeticError("the nonsingular rectangular example lost its full shear section")
    truncated = wave_bounds(4, sp.S.One, 0, example_q, example_w, sp.S.Zero)[0]
    if (truncated["bulk_fraction_bounds_at_global_maximum_shear"] != ["0", "2/3"] or
            truncated["included_bulk_fractions_at_global_maximum_shear"] != ["0", "3/8"]):
        raise ArithmeticError("the order-zero shear bulk restriction failed")
    target = (1-h*h*sp.Rational(11, 60))/2
    outcomes = []
    for q, amplitude in ((q_plane, s), (example_q, s*sp.sqrt(1-2*h*h/3))):
        info, bounds, _, _, norm, ys = wave_bounds(sp.S.One, sp.S.One, amplitude, q, example_w, sp.S.One)
        finite = finite_slice(sp.S.One, sp.S.One, amplitude, q, example_w, sp.S.One,
                              h, norm, ys, bounds, sp.Rational(1, 10**8))
        if sp.Rational(finite["prescribed_physical_bulk"]) != (1-h*h/3)/3:
            raise ArithmeticError("the exact Reuss bulks differ")
        if sp.Rational(finite["scaled_endpoint_error_upper"]) >= sp.Rational(1, 2000):
            raise ArithmeticError("physical error exceeds the stated certificate")
        inner = list(map(sp.Rational, finite["included_physical_shear_interval"]))
        outer = list(map(sp.Rational, finite["all_physical_shears_between"]))
        outcomes.append("attained_or_approached" if inner and inner[0] <= target <= inner[1]
                        else "excluded" if target < outer[0] or target > outer[1] else "undecided")
    if outcomes != ["attained_or_approached", "excluded"]:
        raise ArithmeticError("the cofactor invariant failed to separate the finite crystals")
    comparison = wave_bounds(sp.S.One, sp.S.One, sp.Rational(1, 10), example_q, v,
                             sp.Rational(1, 30), check_contacts=True)[0]
    if (comparison.get("orders_at_smallest_deficit") != [0, 2] or
            sp.sympify(comparison["sharp_smallest_limiting_deficit"]) !=
            sp.Rational(4343, 22500)-8*sp.sqrt(19)/1875):
        raise ArithmeticError("missed the interior supporting projection at comparable coupling")
    distinct_sides = []
    for x, low, outcome in ((0, "11/90", "attained_or_approached"), (1, "7/45", "excluded")):
        result = evaluate({"reference": [4, 1], "bulk_marker": sp.diag(1, 1, -2).tolist(),
                           "shear_marker": sp.diag(1, -1, 0).tolist(), "shear_norm": 1,
                           "fraction_from_voigt": x, "coupling_amplitude": "1/3", "contrast": str(h),
                           "include_layers": x == 0, "shear": str((1-h*h*sp.Rational(7, 50))/2)})
        row = result["finite_crystal"]
        if (result["all_limiting_deficits_between"] != [low, "23/90"] or
                result["included_limiting_deficit_interval"] != [low, "23/90"] or row["pair_test"] != outcome
                or sp.Rational(row["scaled_endpoint_error_upper"]) >= sp.Rational(1, 2000)):
            raise ArithmeticError("incorrect physical or limiting shear at a sharp bulk")
        distinct_sides.append(row["pair_test"])
    diagonal = sp.diag(1, 1, 2, 1, 1, 1).tolist()
    other = sp.diag(1, 3, 2, 1, 1, 1).tolist()
    if joint_hill({"reuss_stiffness": diagonal, "voigt_stiffness": diagonal})["jointly_attainable"]:
        raise ArithmeticError("a varying-bulk crystal passed opposite sides for itself")
    common = joint_hill({"reuss_stiffness": diagonal, "voigt_stiffness": other, "include_layers": True})
    if not common["jointly_attainable"]:
        raise ArithmeticError("an orthogonal finite-contrast pair was rejected")
    return {"verified_layer_geometries": count, "scaled_example_target": "11/60",
            "common_exact_bulk": str((1-h*h/3)/3), "finite_pair_tests": outcomes,
            "same_finite_crystal_at_voigt_and_reuss_bulk": distinct_sides}


if __name__ == "__main__":
    try:
        result = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(result, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
