"""Finite grain textures at every prescribed bulk and quantitative material comparison.

Input a positive-definite Kelvin 'stiffness'. An optional 'angular_radius'
is a Haar partition's radius in radians. 'equal_cell_divisions' selects the
explicit equal-volume partition. A second 'target_stiffness' compares both
entire regions at matching fractional Hill bulk. For a fixed-bulk comparison input
provide its traceless Kelvin 'limiting_source_direction' or 'limiting_target_direction'.
Optional 'symmetry_half_turn_axes' give a limiting bulk band from symmetries of the
source crystal with its hydrostatic coupling removed.
Numeric outputs are floating point.
"""

import itertools
import json
import sys

import numpy as np

from attainable import BASIS, D, DEV_BASIS, E, J, coefficients, kelvin_rotation, laminate, moduli, symmetric


def icosahedron():
    phi = (1+np.sqrt(5))/2
    vertices = [np.roll([0, u, v*phi], k) for k in range(3)
                for u, v in itertools.product((-1, 1), repeat=2)]
    axes = []
    for x, y in itertools.combinations(vertices, 2):
        if np.isclose(np.linalg.norm(x-y), 2):
            axis = (x+y)/np.linalg.norm(x+y)
            if all(abs(axis @ n) < 1-1e-8 for n in axes):
                axes.append(axis)
    return vertices[0]/np.linalg.norm(vertices[0]), np.array(axes)


def shuffle_steps(group):
    if group == "cube":
        diagonals = np.array([[1,1,1], [1,-1,-1], [-1,1,-1], [-1,-1,1]])
        return [((diagonals[j]-diagonals[j-1])/np.sqrt(8), j/(j+1))
                for k in (1, 2, 3) for j in range(k, 0, -1)]
    vertex, axes = icosahedron()
    r = next(n for n in axes if abs(n @ vertex) < 1e-8)
    outside = next(n for n in axes if 1e-8 < abs(n @ vertex) < 1-1e-8)
    p = 1-1/np.sqrt(5)
    def rotated(k):
        return np.cos(k*np.pi/5)*r+np.sin(k*np.pi/5)*np.cross(vertex,r)
    dihedral = [(r, 1/2), (rotated(1), p), (r, 1/2), (rotated(2), p), (r, 1/2)]
    return [*dihedral, (outside, 5/6), *dihedral]


def hydrostatic_shuffle(crystal, steps, reuss):
    material = crystal
    for axis, fraction in steps:
        rotation = kelvin_rotation(2*np.outer(axis, axis)-np.eye(3))
        normal = axis
        if not reuss:
            response = np.einsum("a,aij->ij", material @ E, BASIS)
            cross = np.cross(axis, response @ axis)
            length = np.linalg.norm(cross)
            if length > 32*np.finfo(float).eps*np.linalg.norm(response):
                normal = cross/length
        material = laminate(material, rotation @ material @ rotation.T, fraction, normal)
    return material


def data(raw):
    c = np.asarray(raw, dtype=float)
    if c.shape != (6,6) or not np.all(np.isfinite(c)) or not np.allclose(c, c.T, rtol=1e-13, atol=0):
        raise ValueError("expected a finite symmetric 6 by 6 Kelvin stiffness")
    c = symmetric(c)
    low, high = np.linalg.eigvalsh(c)[[0,-1]]
    if low <= 0:
        raise ValueError("the Kelvin stiffness must be positive definite")
    s = np.linalg.solve(c, np.eye(6))
    bulk = np.array([1/(E @ s @ E), E @ c @ E])
    shear = np.array([5/np.sum(D*s), np.sum(D*c)/5])
    return c, s, high/low, bulk, shear


def angular_error(crystal_data, h, *, quadratic):
    """Absolute physical shear error at fixed bulk for the specified texture."""
    if not np.isfinite(h) or h < 0:
        raise ValueError("the angular radius must be finite and nonnegative")
    c, s, contrast, _, shear = crystal_data
    width = max(0., shear[1]-shear[0])
    if quadratic:
        theta = 3*h
        if theta >= 1/2:
            return width/2
        rate = 4*theta**2/(1-4*theta**2)+2*h**2/(1-2*h**2)
        interpolation = 12*theta**2+8*h**2
    else:
        rate = 2*h
        interpolation = 4*h
    arithmetic_error = interpolation-2*np.expm1(-15*rate)
    order_errors, shear_errors = [], []
    for matrix in (c, s):
        low, high = np.linalg.eigvalsh(matrix)[[0,-1]]
        isotropic = (E @ matrix @ E)*J+(np.sum(D*matrix)/5)*D
        anisotropy = min(np.linalg.norm(matrix-isotropic, 2), (high-low)/2)/low
        delta = arithmetic_error*anisotropy
        order_errors.append(delta)
        shear_errors.append(delta*min(1,anisotropy*(2+anisotropy)))
    log_order = np.log1p(max(order_errors))
    # beta/(1+beta) from both distance-ratio endpoints, without growing exponentials.
    lower_loss = -np.expm1(-24*rate-2*log_order)
    fraction = max(lower_loss/(1+lower_loss), -np.expm1(min(0,24*rate-2*log_order)))
    return min(width, shear[1]*max(shear_errors)+contrast**2*width*fraction)/2


def coupling_data(crystal_data, limiting_direction):
    c, s, _, _, _ = crystal_data
    g = D @ (c @ E)
    if np.linalg.norm(g) <= 64*np.finfo(float).eps*np.linalg.norm(c, 2):
        if limiting_direction is None:
            raise ValueError("specify the limiting coupling direction for a fixed-bulk comparison input")
        g = np.asarray(limiting_direction, dtype=float)
        if (g.shape != (6,) or not np.all(np.isfinite(g)) or np.linalg.norm(g) == 0
                or abs(E @ g) > 1e-12*np.linalg.norm(g)):
            raise ValueError("each limiting direction must be a finite nonzero traceless Kelvin six-vector")
    elif limiting_direction is not None:
        raise ValueError("a varying-bulk input already determines its coupling direction")
    q = g/np.linalg.norm(g)
    inverse_q = s @ q-(s @ E)*((E @ s @ q)/(E @ s @ E))
    return q, inverse_q, q @ inverse_q


def symmetry_bulk_band(source, coupling, axes):
    """Project the hydrostatic coupling onto the common half-turn invariants in (209)."""
    crystal, _, _, bulk, _ = source
    q, _, energy = coupling
    axes = np.asarray(axes, dtype=float)
    if axes.ndim != 2 or axes.shape[1] != 3 or not len(axes) or not np.all(np.isfinite(axes)):
        raise ValueError("symmetry_half_turn_axes must be a nonempty list of finite three-vectors")
    block = symmetric(DEV_BASIS.T @ crystal @ DEV_BASIS)
    constraints = []
    for axis in axes:
        length = np.linalg.norm(axis)
        if not np.isfinite(length) or length == 0:
            raise ValueError("a half-turn axis must have finite positive length")
        axis = axis/length
        rotation = kelvin_rotation(2*np.outer(axis, axis)-np.eye(3))
        action = DEV_BASIS.T @ rotation @ DEV_BASIS
        if np.linalg.norm(action @ block @ action.T-block, 2) > 2e-12*np.linalg.norm(block, 2):
            raise ValueError("a supplied half turn does not preserve the fixed-bulk base stiffness")
        constraints.append(action-np.eye(5))
    _, singular, vectors = np.linalg.svd(np.vstack(constraints), full_matrices=False)
    tol = 64*np.finfo(float).eps*max(1., singular[0])
    invariant = vectors[singular <= tol]
    projected = invariant.T @ (invariant @ (DEV_BASIS.T @ q))
    gamma = np.clip(projected @ np.linalg.solve(block, projected)/energy, 0., 1.)
    forcing = DEV_BASIS.T @ (crystal @ E)
    epsilon_squared = max(0., forcing @ np.linalg.solve(block, forcing)/bulk[1])
    upper = 1+np.sqrt(epsilon_squared*gamma)
    lower = (bulk[0]/bulk[1])/upper
    fraction = gamma/lower
    finite_band = [float(fraction), float(1-fraction)] if fraction <= .5 else []
    softest, stiffest = np.linalg.eigvalsh(block)[[0, -1]]
    shear_low = float(18*upper*softest)
    shear_high = float((lower/2)*np.sqrt(softest)*np.sqrt(stiffest/15))
    common = [shear_low, shear_high] if finite_band and shear_low <= shear_high else []
    return {"invariant_coupling_energy_fraction": float(gamma),
            "full_base_shear_interval_fractional_bulk_band": [float(gamma), float(1-gamma)] if gamma <= .5 else [],
            "finite_shear_transfer_factors": [float(lower), float(upper)],
            "finite_transfer_fractional_bulk_band": finite_band,
            "included_physical_shear_interval_throughout_finite_band": common}


def one_way(source, target, source_coupling, target_coupling):
    c, _, _, a, b = source
    target_c, _, contrast, target_a, target_b = target
    factor = np.linalg.cholesky(c)
    relative = np.linalg.solve(factor, target_c)
    low, high = np.linalg.eigvalsh(symmetric(np.linalg.solve(factor,relative.T).T))[[0,-1]]
    estimates = []
    q1, inverse_q1, d1 = source_coupling
    q2, inverse_q2, d2 = target_coupling
    for reuss, first_axis, second_axis in ((True, inverse_q1, inverse_q2), (False, q1, q2)):
        length1, length2 = np.linalg.norm(first_axis), np.linalg.norm(second_axis)
        h1, h2 = first_axis/length1, second_axis/length2
        dot = h1 @ h2
        angle = np.arctan2(np.linalg.norm(h2-dot*h1),abs(dot))
        order = 1-(contrast-1)*np.expm1(-15*angle)
        left, right = low/order, high*order
        # The coupling magnitudes cancel in fractional bulk coordinates in (204).
        ratio = np.exp(-24*angle)*(d1/d2)
        if reuss:
            ratio *= (length2/length1)**2*(a[0]/target_a[0])
            band = np.array([ratio*left**2,ratio*right**2])
        else:
            band = np.array([ratio/right,ratio/left])
        beta = max(abs(band-1))
        shear_error = max(abs(left-1),abs(right-1))*b[1]
        shear_error += contrast**2*max(0.,target_b[1]-target_b[0])*beta/(1+beta)
        estimates.append(float(shear_error/2))
    return estimates


def evaluate(problem):
    source = data(problem["stiffness"])
    c, _, _, a, _ = source
    steps = shuffle_steps("icosahedron")
    points = [moduli(coefficients(hydrostatic_shuffle(c,steps,reuss), np.array([0.,0.,1.])))
              for reuss in (True,False)]
    result = {"hill_bulk_interval": (a/3).tolist(),
              "attained_pairs_at_equal_icosahedral_fractions": [p.tolist() for p in points]}
    if "angular_radius" in problem or "equal_cell_divisions" in problem:
        if "equal_cell_divisions" in problem:
            n = problem["equal_cell_divisions"]
            if isinstance(n,bool) or not isinstance(n,int) or n < 1:
                raise ValueError("equal_cell_divisions must be a positive integer")
            h = min(np.pi,128*np.sqrt(3)/n)
            result["equal_fraction_quadratic_list_length"] = 8640*n**3
            result["crystal_independent_equal_fraction_list_length"] = 240*n**3
        else:
            h = float(problem["angular_radius"])
        result["angular_radius_used"] = h
        result["equal_texture_uniform_shear_error"] = float(angular_error(source,h,quadratic=True))
        result["prescribed_texture_uniform_shear_error"] = float(angular_error(source,h,quadratic=False))
    if "target_stiffness" in problem or "symmetry_half_turn_axes" in problem:
        source_direction = problem.get("limiting_source_direction")
        source_coupling = coupling_data(source, source_direction)
    if "symmetry_half_turn_axes" in problem:
        result["coupling_symmetry_comparison"] = symmetry_bulk_band(
            source, source_coupling, problem["symmetry_half_turn_axes"])
    if "target_stiffness" in problem:
        target = data(problem["target_stiffness"])
        target_direction = problem.get("limiting_target_direction")
        target_coupling = coupling_data(target, target_direction)
        forward = one_way(source, target, source_coupling, target_coupling)
        reverse = one_way(target, source, target_coupling, source_coupling)
        trivial = max(abs(source[4][0]-target[4][1]),abs(source[4][1]-target[4][0]))/2
        errors = np.minimum(trivial,np.maximum(forward,reverse))
        result["matched_bulk_slice_hausdorff_upper_by_nearer_side"] = errors.tolist()
        result["uniform_matched_bulk_slice_hausdorff_upper"] = float(max(errors))
        if source_direction is not None or target_direction is not None:
            result["fixed_bulk_inputs_use_directional_limiting_slices"] = True
    return result


def verify_group_identities():
    import sympy as sp

    identity = tuple(range(5))
    def product(p,q):
        return tuple(p[k] for k in q)
    r = [tuple((k-j)%5 for j in identity) for k in range(3)]
    p = 1-1/sp.sqrt(5)
    layers = [(r[0],sp.S.Half),(r[1],p),(r[0],sp.S.Half),(r[2],p),(r[0],sp.S.Half)]
    masses = {identity:sp.S.One}
    for turn,f in [*layers, ((1,0,3,2,4),sp.Rational(5,6)), *layers]:
        next_masses = {}
        for rotation,weight in masses.items():
            for key,part in ((rotation,1-f),(product(turn,rotation),f)):
                next_masses[key] = next_masses.get(key,0)+weight*part
        masses = {key:sp.expand(w) for key,w in next_masses.items()}
    if len(masses)!=60 or set(masses.values())!={sp.Rational(1,60)}:
        raise ArithmeticError("the half turns did not produce sixty equal weights")

    turns = [x for x in masses if x!=identity and product(x,x)==identity]
    def character(x):
        if x==identity:
            return 5
        if product(x,x)==identity:
            return 1
        return -1 if product(product(x,x),x)==identity else 0
    gram = sp.Matrix([[3+character(product(x,y)) for y in turns] for x in turns])
    if gram.eigenvals()!={2:5,6:5,8:4,48:1}:
        raise ArithmeticError("half-turn Gram spectrum failed")


def check_examples():
    verify_group_identities()
    rng = np.random.default_rng(197)
    basis = rng.normal(size=(6,6))
    c = basis.T @ basis+np.eye(6)
    s = np.linalg.inv(c)
    for group, size in (("cube", 24), ("icosahedron", 60)):
        steps = shuffle_steps(group)
        orientations = {tuple(np.eye(3).flat): (np.eye(3), 1.)}
        for axis, fraction in steps:
            turn = 2*np.outer(axis, axis)-np.eye(3)
            updated = {}
            for rotation, weight in orientations.values():
                for candidate, part in ((rotation, 1-fraction), (turn @ rotation, fraction)):
                    key = tuple(candidate.round(9).flat)
                    total = updated[key][1] if key in updated else 0.
                    updated[key] = (candidate, total+weight*part)
            orientations = updated
        if len(orientations) != size or any(abs(weight-1/size) > 1e-13 for _, weight in orientations.values()):
            raise ArithmeticError(f"the spatial half turns failed to produce {size} equal grain fractions")
        for reuss in (True,False):
            prepared = hydrostatic_shuffle(c,steps,reuss)
            response = np.linalg.solve(prepared,E) if reuss else prepared @ E
            expected = E*(E @ (s if reuss else c) @ E)
            if not np.allclose(response,expected,rtol=0,atol=1e-12):
                raise ArithmeticError("sharp hydrostatic loading failed")
    axial = np.diag([1.,1.,2.,1.,1.,1.])
    answer = evaluate({"stiffness":axial,"angular_radius":.001,"target_stiffness":axial})
    first, second = answer["attained_pairs_at_equal_icosahedral_fractions"]
    if not np.allclose([first[0],second[0]], [2/5,4/9],rtol=0,atol=1e-13):
        raise ArithmeticError("prescribed equal texture missed the Hill bulks")
    if answer["uniform_matched_bulk_slice_hausdorff_upper"]>1e-12:
        raise ArithmeticError("identical crystal comparison failed")
    q = np.array([1.,-1.,0,0,0,0])/np.sqrt(2)
    base = np.eye(6)+np.outer(q,q)/3
    eps = 1e-5
    comparison = evaluate({"stiffness": base, "limiting_source_direction": q,
                           "target_stiffness": base+eps*(np.outer(E,q)+np.outer(q,E))})
    if not 0 < comparison["uniform_matched_bulk_slice_hausdorff_upper"] < 2e-5:
        raise ArithmeticError("fixed-bulk directional transfer failed")
    axis = np.array([-1., -1., 2., 0., 0., 0.])/np.sqrt(6)
    mixed = np.eye(6)[3]
    base = J+.96*D+.08*np.outer(axis, axis)+.06*np.diag([0, 0, 0, 1, 1, 0])
    direction = (axis+np.sqrt(3)*mixed)/2
    band = evaluate({"stiffness": base, "limiting_source_direction": direction,
                     "symmetry_half_turn_axes": [[1, 0, 0], [1, 1, 0]]})["coupling_symmetry_comparison"]
    if not np.allclose(band["full_base_shear_interval_fractional_bulk_band"], [17/69, 52/69]):
        raise ArithmeticError("the full shear band given by the axial symmetry projection failed")
    stiff = 750000
    base = J+np.outer(axis, axis)+stiff*(D-np.outer(axis, axis))
    forcing = axis/20+75*mixed
    coupled = base+np.outer(E, forcing)+np.outer(forcing, E)
    coupled_data = data(coupled)
    band = symmetry_bulk_band(coupled_data, coupling_data(coupled_data, None), [[1, 0, 0], [1, 1, 0]])
    if (not np.allclose(band["finite_transfer_fractional_bulk_band"], [35/132, 97/132])
            or not np.allclose(band["included_physical_shear_interval_throughout_finite_band"],
                               [18.9, 330*np.sqrt(5)/7])):
        raise ArithmeticError("the finite symmetry rectangle failed")
    errors = [angular_error(data(axial),h,quadratic=True) for h in (.00025,.0005,.001)]
    if not all(3.9 < y/x < 4.1 for x,y in zip(errors,errors[1:])):
        raise ArithmeticError("quadratic exact-bulk orientation rate failed")
    return answer


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:]==["--check-example"] else evaluate(json.load(sys.stdin))
        print(json.dumps(result,indent=2))
    except (ValueError,TypeError,KeyError,ArithmeticError,np.linalg.LinAlgError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
