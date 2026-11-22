"""Exact checks for the coupled bounds and constructions in RESULTS.md."""

import sympy as sp


Q = sp.Rational
I = sp.eye(3)


def off_diagonal(i, j):
    tensor = sp.zeros(3)
    tensor[i, j] = tensor[j, i] = 1
    return tensor


TENSORS = (
    sp.diag(1, 0, 0), sp.diag(0, 1, 0), sp.diag(0, 0, 1),
    off_diagonal(0, 1), off_diagonal(0, 2), off_diagonal(1, 2),
)
LOADS = (
    sp.diag(1, -1, 0), sp.diag(1, 1, -2),
    off_diagonal(0, 1), off_diagonal(0, 2), off_diagonal(1, 2),
)


def inner(a, b):
    return (a.T * b).trace()


def dev(a):
    return a - a.trace() * I / 3


# These loads are orthogonal. Dividing each contraction by the squared norm
# gives the orthonormal-basis sum without introducing square roots.
WEIGHTS = [1 / inner(d, d) for d in LOADS]


def phase_energy(bulk, shear, one_strain):
    trace = sp.Matrix([a.trace() for a in TENSORS])
    deviatoric = sp.Matrix([[inner(dev(a), dev(b)) for b in TENSORS] for a in TENSORS])
    hydrostatic = trace * trace.T
    stiffness = bulk * hydrostatic + 2 * shear * deviatoric
    compliance = hydrostatic / (9 * bulk) + deviatoric / (2 * shear)
    single, family = (stiffness, compliance) if one_strain else (compliance, stiffness)
    return sp.diag(single, *[w * family for w in WEIGHTS])


def translation_maps(a, b, c):
    tensor_columns = []
    scalar_columns = []
    for e in TENSORS:
        tensor_columns.append((a * dev(e)).reshape(9, 1))
        scalar_columns.append([e.trace(), 0])
    for d, w in zip(LOADS, WEIGHTS):
        for s in TENSORS:
            product = (d * dev(s) + dev(s) * d) / 2
            column = w * (b * s.trace() * d + c * dev(product))
            tensor_columns.append(column.reshape(9, 1))
            scalar_columns.append([0, w * inner(d, s)])
    return sp.Matrix.hstack(*tensor_columns), sp.Matrix(scalar_columns).T


def wave_indices(one_strain):
    # For a wave normal to e3 the strain has zero in-plane block and the stress
    # has zero third column.
    compatible = (2, 4, 5)
    equilibrated = (0, 1, 3)
    first, rest = (compatible, equilibrated) if one_strain else (equilibrated, compatible)
    return list(first) + [6 * block + j for block in range(1, 6) for j in rest]


def scalar_embedding():
    # The columns give (I/3, 0) and (0, D -> D/5), in field coordinates.
    result = sp.zeros(36, 2)
    for j in range(3):
        result[j, 0] = Q(1, 3)
    for block, d in enumerate(LOADS, start=1):
        coords = [d[0, 0], d[1, 1], d[2, 2], d[0, 1], d[0, 2], d[1, 2]]
        result[6 * block:6 * block + 6, 1] = sp.Matrix(coords) / 5
    return result


def smallest_positive_pivot(matrix):
    assert matrix == matrix.T
    lower, diagonal = matrix.LDLdecomposition(hermitian=False)
    assert lower * diagonal * lower.T == matrix
    pivot = min(diagonal.diagonal())
    assert pivot > 0
    return pivot


def verify_translation(one_strain, coefficients, penalty):
    phase1 = phase_energy(2, 2, one_strain)
    phase2 = phase_energy(1, 1, one_strain)
    reference, other = (phase1, phase2) if one_strain else (phase2, phase1)
    tensor, scalar = translation_maps(*coefficients)
    translation = reference - tensor.T * tensor - scalar.T * penalty * scalar
    smallest_positive_pivot(penalty)
    indices = wave_indices(one_strain)
    other_pivot = smallest_positive_pivot(other - translation)
    wave_pivot = smallest_positive_pivot(translation.extract(indices, indices))

    embedding = scalar_embedding()
    assert scalar * embedding == sp.eye(2)
    assert tensor * embedding == sp.zeros(9, 2)
    shift = sp.diag(2, Q(1, 20)) if one_strain else sp.diag(Q(1, 9), Q(2, 5))
    assert embedding.T * translation * embedding == shift - penalty
    # Eliminate the non-scalar wave variables with prescribed scalar coordinates.
    base = (reference - tensor.T * tensor).extract(indices, indices)
    wave_scalars = scalar[:, indices]
    best_penalty = (wave_scalars * base.inv() * wave_scalars.T).inv()
    smallest_positive_pivot(best_penalty - penalty)
    return other_pivot, wave_pivot, best_penalty


def shifted_mean(first, second, fraction_first, shift):
    return 1 / (fraction_first / (first + shift) + (1 - fraction_first) / (second + shift)) - shift


def matrix_laminate(matrix, core, fraction_core):
    bulk, shear = matrix
    bulk_shift = 4 * shear / 3
    shear_shift = shear * (9 * bulk + 8 * shear) / (6 * (bulk + 2 * shear))
    return (
        shifted_mean(core[0], bulk, fraction_core, bulk_shift),
        shifted_mean(core[1], shear, fraction_core, shear_shift),
    )


def verify_laminates():
    stiff = (Q(2), Q(2))
    soft = (Q(1), Q(1))
    # First recipe has stiff matrix grains in a soft outer matrix.
    grain = matrix_laminate(stiff, soft, Q(11, 50))
    left = matrix_laminate(soft, grain, Q(25, 39))
    assert Q(25, 39) * (1 - Q(11, 50)) == Q(1, 2)
    # Second recipe has soft matrix grains in a stiff outer matrix.
    grain = matrix_laminate(soft, stiff, Q(5, 17))
    right = matrix_laminate(stiff, grain, Q(17, 24))
    assert 1 - Q(17, 24) + Q(17, 24) * Q(5, 17) == Q(1, 2)
    assert left == (Q(84, 59), Q(11181, 7931))
    assert right == (Q(84, 59), Q(633, 449))
    assert left[1] < right[1] < Q(244907, 172953)
    print(f"Two isotropic laminate recipes at bulk {left[0]} give shears {left[1]} and {right[1]}.")


def verify_comparison(upper_penalty, lower_penalty):
    # Arithmetic and reciprocal phase averages with geometrical parameter z = 1/2.
    m, t = Q(3, 2), Q(3, 4)
    x_low, x_high = 4 / (3 * t), 4 * m / 3
    y_high = (208 * m + 15 * m**2) / (160 + 46 * m)
    y_low = (15 + 104 * t) / (46 * t + 80 * t**2)
    upper_gap = Q(2, 5) - (x_low - Q(3, 5)) * (1 / y_high - Q(1, 3))
    lower_gap = Q(45, 128) - (1 / x_high - Q(1, 16)) * (y_low - Q(2, 5))
    assert upper_gap == Q(779, 62235) and lower_gap == Q(501, 33920)

    upper = 1 / (Q(1, 3) + Q(2, 5) / (x_low - Q(3, 5)))
    lower = Q(2, 5) + Q(45, 128) / (1 / x_high - Q(1, 16))
    for x, old, new, expected in [
        (x_low, y_high, upper, (Q(84, 59), Q(7813, 5514), Q(905, 639))),
        (x_high, y_low, lower, (Q(10, 7), Q(398, 283), Q(2131, 1514))),
    ]:
        values = tuple(shifted_mean(2, 1, Q(1, 2), y) for y in (x, old, new))
        assert values == expected
    x = sp.symbols("x")
    upper_diag = x + 2 - upper_penalty[0, 0]
    upper_curve = 1 / (10 * upper_penalty[0, 1]**2 / upper_diag
                       + 10 * upper_penalty[1, 1] - Q(1, 2))
    lower_diag = 1 / (9 * x) + Q(1, 9) - lower_penalty[0, 0]
    lower_curve = Q(5, 2) * (lower_penalty[0, 1]**2 / lower_diag + lower_penalty[1, 1]) - 1
    assert sp.cancel(upper_curve - 3 * (22926 * x - 16919) / (24546 * x + 4771)) == 0
    assert sp.cancel(lower_curve - (135753 * x + 328996) / (4 * (157916 - 17187 * x))) == 0
    for bulk, old, curve, expected in [
        (x_low, y_high, upper_curve, Q(244907, 172953)),
        (x_high, y_low, lower_curve, Q(1889089, 1341754)),
    ]:
        k, before, after = (shifted_mean(2, 1, Q(1, 2), y) for y in (bulk, old, curve.subs(x, bulk)))
        assert after == expected
        print(f"At bulk {k} the fixed-coefficient bound gives {after} versus comparison {before}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    upper = verify_translation(
        True, (Q(17, 10), Q(1, 10), Q(1, 3)),
        sp.Matrix([[Q(13, 5), Q(1, 5)], [Q(1, 5), Q(1, 12)]]),
    )
    lower = verify_translation(
        False, (Q(5, 8), Q(3, 10), Q(5, 4)),
        sp.Matrix([[Q(17, 144), Q(1, 8)], [Q(1, 8), Q(14, 25)]]),
    )
    assert upper[:2] == (Q(93, 22772), Q(9, 13373))
    assert lower[:2] == (Q(27, 176), Q(1911559, 91581221))
    print(f"Upper shear certificate has minimum exact pivots {upper[0]} and {upper[1]}.")
    print(f"Lower shear certificate has minimum exact pivots {lower[0]} and {lower[1]}.")
    verify_comparison(upper[2], lower[2])
    verify_laminates()
    from verify_envelope import verify_optimized_envelope
    from attainable import verify_constructions
    from verify_planar import verify_planar_finite, verify_planar_void
    from verify_porous_3d import verify_porous_3d
    from verify_porous_cells import verify_porous_cells
    from verify_rigid import verify_rigid
    from verify_rigid_region import verify_rigid_region
    from verify_planar_rigid import verify_planar_rigid
    from verify_planar_links import verify_planar_links
    from verify_planar_gear import verify_planar_gear
    from verify_kagome import verify_kagome
    from verify_near_shear import verify_near_shear
    from verify_bulk_sections import verify_bulk_sections
    from verify_complementary_planar import verify_complementary_planar
    from verify_fluid_region import verify_fluid_region
    from verify_spatial_fluid import verify_spatial_fluid
    from verify_spatial_maximum_bulk import verify_spatial_maximum_bulk
    from verify_shear_rigid import verify_shear_rigid
    from verify_high_contrast_sections import verify_high_contrast_sections
    from verify_single_modulus_limits import verify_single_modulus_limits
    from verify_honeycomb_sections import verify_honeycomb_sections
    from verify_graded_joints import verify_graded_joints
    from verify_higher_bulk_fluid import verify_higher_bulk_fluid
    from verify_spatial_shear_projection import verify_spatial_shear_projection
    from verify_spatial_shear_witness import verify_spatial_shear_witness
    from verify_planar_stiff_deficit import verify_planar_stiff_deficit
    from verify_spatial_bulk_tangent import verify_spatial_bulk_tangent
    from verify_planar_bulk_tangent import verify_planar_bulk_tangent
    from verify_planar_branch_laminates import verify_planar_branch_laminates
    from verify_planar_matrix_tangents import verify_planar_matrix_tangents
    from verify_spatial_lower_shear import verify_spatial_lower_shear
    from verify_planar_zero_bulk_corner import verify_planar_zero_bulk_corner
    from verify_complementary_high_bulk import verify_complementary_high_bulk
    from verify_cubic_voigt import verify_cubic_voigt
    from verify_spatial_cubic_sections import verify_spatial_cubic_sections
    from verify_spatial_concentration_layers import verify_spatial_concentration_layers
    from verify_spatial_angular_minors import verify_spatial_angular_minors
    from verify_planar_dilute_edge import verify_planar_dilute_edge
    from verify_triangular_sections import verify_triangular_sections
    from verify_dilute_singular import verify_dilute_singular

    verify_optimized_envelope()
    verify_constructions()
    verify_planar_finite()
    verify_planar_void()
    verify_porous_3d()
    verify_porous_cells()
    verify_rigid()
    verify_rigid_region()
    verify_planar_rigid()
    verify_planar_links()
    verify_planar_gear()
    verify_kagome()
    verify_near_shear()
    verify_bulk_sections()
    verify_complementary_planar()
    verify_fluid_region()
    verify_spatial_fluid()
    verify_spatial_maximum_bulk()
    verify_shear_rigid()
    verify_high_contrast_sections()
    verify_single_modulus_limits()
    verify_honeycomb_sections()
    verify_graded_joints()
    verify_higher_bulk_fluid()
    verify_spatial_shear_projection()
    verify_spatial_shear_witness()
    verify_planar_stiff_deficit()
    verify_spatial_bulk_tangent()
    verify_planar_bulk_tangent()
    verify_planar_branch_laminates()
    verify_planar_matrix_tangents()
    verify_spatial_lower_shear()
    verify_planar_zero_bulk_corner()
    verify_complementary_high_bulk()
    verify_cubic_voigt()
    verify_spatial_cubic_sections()
    verify_spatial_concentration_layers()
    verify_spatial_angular_minors()
    verify_planar_dilute_edge()
    verify_triangular_sections()
    verify_dilute_singular()
