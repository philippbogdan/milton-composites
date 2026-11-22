"""Exact checks for the planar kagome solid–void construction."""

import sympy as sp


def verify_sliding_walls():
    tau, f, alpha = sp.symbols("tau f alpha", positive=True)
    for dim in (2, 3):
        axes = [sp.eye(dim)[:, i] for i in range(dim)]
        pairs = [(axes[i], axes[j]) for i in range(dim) for j in range(i+1, dim)]
        pairs.extend(((axes[0]+axes[j])/sp.sqrt(2), (axes[0]-axes[j])/sp.sqrt(2))
                     for j in range(1, dim))
        stress = sp.Matrix(dim, dim, lambda i, j: sp.Symbol(f"s{min(i, j)}{max(i, j)}"))
        shears = []
        for normal, tangent in pairs:
            assert normal.dot(normal) == tangent.dot(tangent) == 1
            assert normal.dot(tangent) == 0
            shear = (normal*tangent.T + tangent*normal.T)/2
            assert shear.trace() == 0
            shears.append(shear.reshape(dim**2, 1))
            projector = sp.eye(dim) - normal*normal.T
            wall = stress - projector*stress*projector
            base = stress + tau*projector*stress*projector/(1-tau)
            assert ((wall - stress)*normal).applyfunc(sp.expand) == sp.zeros(dim, 1)
            assert ((base - stress)*normal).applyfunc(sp.factor) == sp.zeros(dim, 1)
            assert (tau*wall + (1-tau)*base - stress).applyfunc(sp.factor) == sp.zeros(dim)
        count = dim*(dim+1)//2 - 1
        assert sp.Matrix.hstack(*shears).rank() == len(pairs) == count
        volume = 1 - (1-tau)**count
        base_fraction = (f-alpha*volume)/(1-volume)
        actual = base_fraction
        for _ in pairs:
            actual = (1-tau)*actual + tau*alpha
        assert sp.factor(actual - f) == 0


def verify_kagome():
    root3 = sp.sqrt(3)
    e1, e2 = sp.Matrix([1, 0]), sp.Matrix([1, root3])/2
    directions = (e1, e2, e2-e1)
    gram = sp.Matrix([[(a.dot(b))**2 for b in directions] for a in directions])
    assert gram == (3*sp.eye(3)+sp.ones(3))/4
    assert sp.Matrix.hstack(2*e1, 2*e2).det() == 2*root3
    rotation = sp.Matrix([[sp.Rational(24, 25), -sp.Rational(7, 25)],
                          [sp.Rational(7, 25), sp.Rational(24, 25)]])
    assert rotation.T*rotation == sp.eye(2)
    quarter_turn = sp.Matrix([[0, -1], [1, 0]])
    cosine, sine = rotation[0, 0], rotation[1, 0]
    for direction in directions:
        upper, lower = rotation*direction, -rotation.T*direction
        upper_velocity, lower_velocity = quarter_turn*upper, -quarter_turn*lower
        assert sp.expand(upper_velocity.dot(upper)) == sp.expand(lower_velocity.dot(lower)) == 0
        # The moving period is the difference of the two incident-node positions.
        assert ((upper - lower) - 2*cosine*direction).applyfunc(sp.expand) == sp.zeros(2, 1)
        assert ((upper_velocity-lower_velocity)*(-cosine/sine) -
                (upper-lower)).applyfunc(sp.expand) == sp.zeros(2, 1)

    # Forces on the three node classes, using the same orientation on both triangles.
    def equilibrium(up, down):
        columns = []
        for transform in (up, down):
            for direction, (start, end) in zip(directions, ((0, 1), (0, 2), (1, 2))):
                force = transform*direction
                column = sp.zeros(6, 1)
                column[2*start:2*start+2, 0] = force
                column[2*end:2*end+2, 0] = -force
                columns.append(column)
        return sp.Matrix.hstack(*columns)

    straight = equilibrium(sp.eye(2), -sp.eye(2))
    assert straight.rank() == 3
    assert straight*sp.Matrix.vstack(sp.eye(3), sp.eye(3)) == sp.zeros(6, 3)
    twisted = equilibrium(rotation, -rotation.T)
    modes = sp.Matrix.hstack(*twisted.nullspace()).applyfunc(sp.radsimp)
    assert modes.cols == 2 and (sp.ones(1, 6)*modes).applyfunc(sp.expand) == sp.zeros(1, 2)
    stress_columns = []
    for transform in (rotation, -rotation.T):
        for direction in directions:
            tangent = transform*direction
            stress_columns.append((tangent*tangent.T).reshape(4, 1))
    mean_map = sp.Matrix.hstack(*stress_columns)
    assert (mean_map*modes).rank() == 2
    a, b = sp.symbols("a b")
    load = sp.Matrix([[a, b], [b, -a]])
    volume = 2*root3*cosine**2
    tensions = []
    for transform in (rotation.T, rotation):
        triangle_stress = volume*transform*load/(2*cosine)
        assert triangle_stress == triangle_stress.T
        tensions.extend(sp.Rational(4, 3)*u.dot(triangle_stress*u) for u in directions)
    tensions = sp.Matrix(tensions)
    assert (twisted*tensions).applyfunc(sp.expand) == sp.zeros(6, 1)
    assert (mean_map*tensions - volume*load.reshape(4, 1)).applyfunc(sp.expand) == sp.zeros(4, 1)

    k, m, f, p = sp.symbols("k m f p", positive=True)
    g_scale = f/(3*p)
    coefficient = p*(1-p) + p/g_scale - p - 2*p**2
    assert sp.factor(coefficient - 3*p**2*(1-f)/f) == 0
    young = 4*k*m/(k+m)
    ceiling = f*k*m/((2-f)*k + 2*(1-f)*m)
    assert sp.factor(1/(2*m) + 4*(1-f)/(f*young) - 1/(2*ceiling)) == 0
    values = sp.Matrix([a, b, -a-b])
    assert sp.expand((values.T*gram*values)[0] - 3*values.dot(values)/4) == 0
    assert ceiling.subs({k: 1, m: 1, f: sp.Rational(1, 2)}) == sp.Rational(1, 5)

    columns = sp.Matrix.hstack(*[sp.Matrix([u[0]**2, u[1]**2, sp.sqrt(2)*u[0]*u[1]])
                                 for u in directions])
    eta = sp.symbols("eta", positive=True)
    for active_count in (1, 2):
        weights = sp.diag(*[(1-eta)/active_count + eta/3 if i < active_count else eta/3
                            for i in range(3)])
        moments = columns*weights*columns.T
        active_stress = columns[:, :active_count]*values[:active_count, :]
        cost = sp.factor((active_stress.T*moments.inv()*active_stress)[0])
        assert sp.expand(sp.limit(cost, eta, 0) -
                         active_count*sum(v**2 for v in values[:active_count])) == 0

    # Exact areas of material classes, before the vanishing midpoint cuts.
    single, double = 3*p-6*p**2, 3*p**2
    assert sp.factor(single*g_scale + double*2*g_scale - f) == 0
    optimal = 2*(1-f)/f
    capped = 2*f/(3*f-1)
    extra = 2*(2*f-1)**2/(f*(3*f-1))
    assert sp.factor(capped - optimal - extra) == 0
    single_fraction = (f-double)/single
    t_template = 2*(single/single_fraction + 4*double - 9*p**2)/(9*p**2)
    assert sp.factor(t_template.subs(p, sp.Rational(1, 3)) - capped) == 0
    derivative = 4*(1-2*p)*(3*p-2*f)/(f-3*p**2)**2
    assert sp.factor(sp.diff(t_template, p) - derivative) == 0
    c = sp.Rational(533, 625)
    honeycomb = (2*(1-f) + (1/c-1)*(3-2*f))/f
    bulk = f*k*m/(m+(1-f)*k)
    assert sp.factor((1/ceiling + 1/bulk)/c - 1/bulk -
                     (1/m + (1/k+1/m)*honeycomb)) == 0
    left, right = sp.Rational(7, 12), sp.Rational(17, 20)
    w = sp.Rational(3, 8)
    assert w*left + (1-w)*right == sp.Rational(3, 4)
    mixed = w*capped.subs(f, left) + (1-w)*honeycomb.subs(f, right)
    assert 1/(1+2*mixed) == sp.Rational(2091, 6143)
    u, prescribed, maximum_bulk, maximum_shear = sp.symbols("u x K M", positive=True)
    fraction = u*(maximum_bulk-prescribed)/(maximum_bulk*(prescribed+u))
    interpolated = 1/(fraction/u + (1-fraction)/maximum_shear)
    curve = maximum_shear*maximum_bulk*(prescribed+u)/(
        maximum_shear*maximum_bulk + prescribed*(maximum_bulk+u-maximum_shear))
    assert sp.cancel(interpolated - curve) == 0
    assert curve.subs({maximum_bulk: sp.Rational(3, 5), maximum_shear: sp.Rational(3, 7),
                       prescribed: sp.Rational(3, 10), u: 1/(1+2*mixed)}) == sp.Rational(39339, 98111)

    eps = sp.symbols("eps", positive=True)
    for delta, width in ((eps**3, 1), (eps**4, eps)):
        angle = reg = eps
        assert delta/(angle**2*width) == eps
        assert reg + angle + angle**2/reg == 3*eps
    endpoint_p = sp.Rational(1, 3) - eps
    r = root3*endpoint_p/2
    clearance = sp.Rational(1, 2) - root3*r
    assert sp.expand(clearance) == 3*eps/2
    uncovered = (1-single-double).subs(p, endpoint_p)
    deficit = sp.Rational(1, 2) - 3*endpoint_p/2
    assert sp.limit(uncovered, eps, 0) == sp.Rational(1, 3)
    assert sp.limit(deficit/(eps*uncovered), eps, 0) == sp.Rational(9, 2)
    verify_sliding_walls()
    print("The sliding kagome realizes the planar Hashin–Shtrikman shear ceiling at zero bulk through one-half solid.")
    print("Dense-fraction shear estimates and the two- and three-dimensional sliding-wall trials verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_kagome()
