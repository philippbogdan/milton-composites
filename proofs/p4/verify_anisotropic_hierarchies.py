"""Exact identities for anisotropic columnar mixtures, edge tests and thin shells."""

from itertools import combinations, product

import sympy as sp

from verify_trace_isotropization import layer


def equal_matrix(actual, expected):
    assert (actual - expected).applyfunc(sp.cancel).is_zero_matrix


def columnar_stacks():
    p = sp.Rational(3, 10)
    first = sp.Matrix([[4, 1, 2], [1, 3, -1], [2, -1, 5]])
    second = sp.Matrix([[4, 1, -1], [1, 3, 1], [-1, 1, 4]])
    mean = p * first + (1 - p) * second
    axial = sp.eye(3)[:, 2]
    grains = []
    for x, y in [(1, 2), (3, -1), (0, 1)]:
        normal = sp.Matrix([x, y, 0])
        flux = (first - second) * normal
        correction = (axial.dot(flux))**2 / normal.dot(mean * normal)
        grain = layer(first, second, normal, p)
        equal_matrix(grain, mean - p * (1 - p) * correction * axial * axial.T)
        grains.append(grain)
    weights = [sp.Rational(1, 7), sp.Rational(2, 7), sp.Rational(4, 7)]
    transverse = sp.Matrix([2, 3, 0])
    combined = layer(grains[0], grains[1], transverse, weights[0] / sum(weights[:2]))
    combined = layer(combined, grains[2], transverse, sum(weights[:2]))
    equal_matrix(combined, sum((t * g for t, g in zip(weights, grains)), sp.zeros(3)))


def mirror_grains():
    w, b, epsilon = sp.symbols("w b epsilon")
    def B(r):
        return 1 + r * w
    t = b + epsilon
    x, _, z_axis = [sp.eye(3)[:, j] for j in range(3)]
    lx, ly = sp.diag(B(1), 1, 1), sp.diag(1, B(1), 1)
    common = layer(lx, ly, z_axis, t)
    grain = layer(ly, common, x, b / t)
    equal_matrix(grain, sp.diag(1 + epsilon * w / B(b), B(1 - epsilon), 1))

    # The physical laminate at a transverse normal has the predicted trace.
    c, s = sp.Rational(3, 5), sp.Rational(4, 5)
    v = sp.Matrix([c, s, 0])
    plus, minus = c * v + s * z_axis, c * v - s * z_axis
    n = sp.Matrix([5, 12, 0]) / 13
    p = sp.symbols("p")
    physical = layer(sp.eye(3) + w * plus * plus.T, sp.eye(3) + w * minus * minus.T, n, p)
    substitutions = {epsilon: 4 * p * (1 - p) * s**2, b: c**2 * v.dot(n)**2}
    assert sp.cancel(physical.trace() - grain.trace().subs(substitutions)) == 0
    frame = sp.Matrix.hstack(z_axis, v, z_axis.cross(v))
    equal_matrix(frame.T * physical.subs(p, sp.Rational(1, 2)) * frame,
                 grain.subs(substitutions).subs(p, sp.Rational(1, 2)))

    z = sp.symbols("z")
    points = [sp.Rational(1, 10), sp.Rational(2, 5), sp.Rational(9, 20)]
    triangle = 1 + w / 6 + sum(w / (18 * B(value)) for value in points)
    result = sp.cancel((1 + z) / 2 * triangle.subs(w, -(z - 1)**2 / (z + 1)**2))
    denominator = sp.Poly(sp.denom(result), z)
    assert denominator.degree() == denominator.count_roots(-sp.oo, 0) == 7
    assert denominator.gcd(denominator.diff()).degree() == 0
    assert result.subs(z, 1) == 1 and sp.diff(result, z).subs(z, 1) == sp.Rational(1, 2)

    # A mixture of harmonic kernels preserves the two common tangential laws.
    weights = [sp.Rational(1, 4), sp.Rational(3, 4)]
    shares = [sp.Rational(1, 3), sp.Rational(4, 5)]
    layers = [layer(lx, ly, x, q) for q in shares]
    harmonic_mixture = sum(t * B(1) / B(1 - q) for t, q in zip(weights, shares))
    slope = sum(t * q for t, q in zip(weights, shares))
    equal_matrix(layer(*layers, z_axis, weights[0]), sp.diag(harmonic_mixture, B(1 - slope), 1))


def edge_modes():
    a, b, delta, t, k, l = sp.symbols("a b delta t k l", nonzero=True, real=True)
    def rotation(angle, mass):
        c, s = sp.cos(l * angle), sp.sin(l * angle)
        return sp.Matrix([[c, s / (l * mass)], [-l * mass * s, c]])

    full = rotation(a, k) * rotation(2 * sp.pi - b, 1)
    characteristic = (sp.cos(l * (2 * sp.pi + a - b))
                      - delta * sp.sin(l * a) * sp.sin(l * (2 * sp.pi - b))
                      - sp.cosh(l * t))
    physical_delta = (k + 1 / k) / 2 - 1
    mismatch = full.trace() / 2 - sp.cosh(l * t) - characteristic.subs(delta, physical_delta)
    assert sp.trigsimp(sp.expand_trig(mismatch)) == 0
    derivative = sp.diff(characteristic, l).subs(l, 1)
    supplementary = derivative.subs({a: sp.pi - a, b: sp.pi - b, t: -t}, simultaneous=True)
    difference = sp.pi * (4 * sp.sin(a - b) + delta * (3 * sp.sin(a) * sp.cos(b)
                                                          - sp.cos(a) * sp.sin(b)))
    assert sp.trigsimp(sp.expand_trig(supplementary - derivative - difference)) == 0

    x, y, coupling = sp.symbols("x y coupling")
    G = sp.Matrix([[x, coupling], [coupling, y]])
    I = sp.eye(2)
    n1, n2 = I[:, 0], sp.Matrix([3, 4]) / 5
    plus = I - n1 * n1.T * (G - I) / n1.dot(G * n1)
    minus = I + n2 * n2.T * (G - I)
    expected = -sp.det(sp.Matrix.hstack(n1, n2))**2 * (G - I).det() / n1.dot(G * n1)
    assert sp.cancel((minus * plus - I).det() - expected) == 0

    terms = sp.symbols("xx yy zz xy yz zx")
    xx, yy, zz, xy, yz, zx = terms
    S = sp.Matrix([[xx, xy, zx], [xy, yy, yz], [zx, yz, zz]])
    normals = [sp.Matrix(vec) for vec in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
    equations = []
    for n, m in combinations(normals, 2):
        u, v = n + m, n - m
        equations.append(u.dot(S * u) / u.dot(u) - v.dot(S * v) / v.dot(v))
    constraints, _ = sp.linear_eq_to_matrix(equations, terms)
    assert constraints.nullspace() == [sp.Matrix([1, 1, 1, 0, 0, 0])]


def closed_angle_sum():
    # Interior dihedral angle variations for all linear strains of a tetrahedron.
    identity = sp.eye(3)
    vertices = [sp.zeros(3, 1)] + [identity[:, i] for i in range(3)]
    normals = [sp.ones(3, 1) / sp.sqrt(3)] + [-identity[:, i] for i in range(3)]
    strain = sp.Matrix(3, 3, sp.symbols("m0:9"))
    rates = [-(identity - n * n.T) * strain.T * n for n in normals]
    weighted_sum = 0
    for i, j in combinations(range(4), 2):
        k, l = sorted(set(range(4)) - {i, j})
        edge_length = (vertices[l] - vertices[k]).norm()
        angle_rate = (rates[i].dot(normals[j]) + normals[i].dot(rates[j]))
        angle_rate /= normals[i].cross(normals[j]).norm()
        weighted_sum += edge_length * angle_rate
    assert sp.expand(weighted_sum) == 0


def determinant_stacks():
    a, b, c, d, e, f = sp.symbols("a b c d e f")
    identity = sp.eye(3)
    tensor = sp.Matrix([[a, d, e], [d, b, f], [e, f, c]])
    original_det = tensor.det()
    for i in range(2):
        normal = identity[:, i]
        reflection = identity - 2 * normal * normal.T
        tensor = layer(tensor, reflection * tensor * reflection, normal, sp.Rational(1, 2))
        assert sp.cancel(tensor.det() - original_det) == 0
    assert tensor.is_diagonal()
    diagonal = sp.diag(a, b, c)
    permuted = sp.diag(b, a, c)
    combined = layer(diagonal, permuted, identity[:, 0], sp.Rational(1, 2))
    assert sp.cancel(combined.det() - diagonal.det()) == 0
    assert sp.cancel(diagonal.trace() - combined.trace() - (a - b)**2 / (2 * (a + b))) == 0


def hierarchy_energy_corrections():
    # Optimize once over all replacement gradient variables, including the signed
    # errors attached to incoming fields, and compare with the original root.
    identity = sp.eye(3)
    high, low = sp.Rational(8, 7) * identity, identity
    x, y, z = [identity[:, i] for i in range(3)]
    p_root = sp.Rational(2, 5)
    shares = [sp.Rational(1, 4), sp.Rational(3, 4)]
    originals = [layer(high, low, normal, p) for normal, p in zip([z, x + y], shares)]
    new_normals = [y, x]
    replacements = [layer(high, low, normal, p) for normal, p in zip(new_normals, shares)]
    root = layer(originals[1], originals[0], x + z, p_root)
    root_error = root - layer(originals[1], originals[0], z, p_root)
    quadratic, coupling, constant = sp.zeros(3), sp.zeros(3), root_error.copy()
    for branch, p in enumerate(shares):
        volume = p_root if branch else 1 - p_root
        incoming = sp.zeros(3)
        incoming[:, 0] = (branch - p_root) * z
        error = originals[branch] - replacements[branch]
        quadratic += volume * incoming.T * error * incoming
        coupling += volume * incoming.T * error
        constant += volume * error
        for label, coefficient in enumerate([low, high]):
            weight = volume * (p if label else 1 - p)
            gradient = incoming.copy()
            gradient[:, branch + 1] = (label - p) * new_normals[branch]
            quadratic += weight * gradient.T * coefficient * gradient
            coupling += weight * gradient.T * coefficient
            constant += weight * coefficient
    assert quadratic.is_positive_definite
    equal_matrix(constant - coupling.T * quadratic.inv() * coupling, root)


def centered_product_degrees():
    h = sp.symbols("h")
    identity = sp.eye(2)
    means = [sp.Matrix([[j, 1], [0, -j]]) for j in range(1, 5)]
    changes = [sp.Matrix([[1, -j], [2, j]]) for j in range(1, 5)]
    selected = {0, 2, 3}
    projected = sp.zeros(2)
    for signs in product([-1, 1], repeat=4):
        field = identity
        for sign, mean, change in zip(signs, means, changes):
            field = (identity + h * (mean + sign * change)) * field
        projected += sp.prod(signs[j] for j in selected) * field / 16
    expected = identity
    for j, (mean, change) in enumerate(zip(means, changes)):
        factor = h * change if j in selected else identity + h * mean
        expected = factor * expected
    equal_matrix(projected, expected)
    assert all(sp.Poly(entry, h).nth(k) == 0 for entry in projected for k in range(len(selected)))


def thin_sheets():
    t, d = sp.symbols("t d")
    p = 1 - (1 - t)**3
    B = sp.Matrix([[3, 1, 0], [1, 4, 1], [0, 1, 5]])
    D = d * sp.Matrix([[1, 2, -1], [2, 0, 1], [-1, 1, 2]])
    A = B - D
    e = sp.Matrix([2, -1, 3])
    normals = [sp.eye(3)[:, i] for i in range(3)]
    local_fields = [-n * n.dot(D * e) / n.dot(B * n) for n in normals]
    mean_shift = t * sum(local_fields, sp.zeros(3, 1))
    trial_energy = 0
    residual_square = 0
    for occupied in product([0, 1], repeat=3):
        count = sum(occupied)
        weight = t**count * (1 - t)**(3 - count)
        E = e - mean_shift
        comparison_flux = A * E
        for flag, n, g in zip(occupied, normals, local_fields):
            if flag:
                E += g
                bracket = D * e + B * g
                assert sp.expand(n.dot(bracket)) == 0
                comparison_flux += bracket
        flux = (B if count else A) * E
        trial_energy += weight * E.dot(flux)
        residual_square += weight * (flux - comparison_flux).dot(flux - comparison_flux)
    expected = e.dot((A + p * D) * e) + t * sum(e.dot(D * g) for g in local_fields)
    for expression in [trial_energy - expected, residual_square]:
        polynomial = sp.Poly(expression, t, d)
        assert polynomial and all(i >= 2 and j >= 2 for i, j in polynomial.monoms())

    a, b, q = sp.symbols("a b q", positive=True)
    coated = b + (1 - q) * (a - b) / (1 + q * (a - b) / (3 * b))
    corrected = (1 - q) * a + q * b - q * (1 - q) * (a - b)**2 / (3 * b + q * (a - b))
    assert sp.cancel(coated - corrected) == 0
    assert sp.cancel(sp.diff(coated, q).subs(q, 0) - (b - a) + (a - b)**2 / (3 * b)) == 0


if __name__ == "__main__":
    columnar_stacks()
    mirror_grains()
    edge_modes()
    closed_angle_sum()
    thin_sheets()
    determinant_stacks()
    hierarchy_energy_corrections()
    centered_product_degrees()
    print("Verified layer identities, seven poles, edge sums, thin shells, determinants and tree energies.")
