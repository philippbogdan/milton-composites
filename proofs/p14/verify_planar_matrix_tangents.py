"""Global polarization bound and sharp tangents at both planar matrix endpoints."""

import sympy as sp

from verify_bounds import Q


def shifted(first, second, share, shift):
    return 1 / (share/(first + shift) + (1-share)/(second + shift)) - shift


def coefficient(k, m, l, n):
    if l < k:
        return (l-k)*(k+m)*n / ((l+m)*m*(n-m))
    return (l-k)*(l+n)*(k*m+k*n+2*m*n) / ((l+m)*(n-m)*(l*m+l*n+2*m*n))


def verify_coefficients():
    k, m, l, n, x = sp.symbols("k m l n x", positive=True)
    h, t = l-k, n-m
    a = 1/(k+m)
    eta = 1/m-a
    c = 1/t+1/m
    H = 1/(1/h+a)
    xi = a*a*H
    first = H*c
    b1 = c-eta-xi
    second = H*b1*(2*c-eta)/(2*c-eta-xi)
    assert sp.factor(first-(l-k)*(k+m)*n/((l+m)*m*(n-m))) == 0
    assert sp.factor(second-(l-k)*(l+n)*(k*m+k*n+2*m*n)/((l+m)*(n-m)*(l*m+l*n+2*m*n))) == 0
    assert sp.factor(second-first+H*(eta+xi*(c-eta)/(2*c-eta))/(1-xi/(2*c-eta))) == 0

    inv_contrast = sp.diag(1/h, 1/t, 1/t)
    single = sp.Matrix([[a, a, 0], [a, a, 0], [0, 0, 1/m]])
    pair = sp.diag(a, a, 1/m)
    changes = [
        (single, sp.Matrix([[0, 1, 0], [1, x, 0], [0, 0, -x]]), second),
        (pair, sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]), first),
    ]
    for green, change, expected in changes:
        J = change*(inv_contrast+green).inv()*change
        ratio = (J[1, 1]+J[2, 2])/J[0, 0]
        assert sp.factor(ratio.subs(x, H*a*c/(2*c-eta-xi))-expected) == 0
        assert sp.factor(sp.diff(ratio, x).subs(x, H*a*c/(2*c-eta-xi))) == 0


def verify_examples():
    f = Q(1, 2)
    for k, m, l, n, expected_slope, midpoint_bound in [
        (1, 1, 2, 2, Q(140, 363), Q(1291, 943)),
        (2, 2, 1, 1, Q(196, 507), Q(2186, 1585)),
        (2, 1, 1, 2, -Q(75, 128), None),
        (1, 2, 2, 1, -Q(1029, 1805), None),
        (1, 1, 0, 2, -Q(72, 121), None),
    ]:
        k, m, l, n = map(Q, (k, m, l, n))
        bulk = shifted(k, l, f, m)
        shear = shifted(m, n, f, k*m/(k+2*m))
        R = coefficient(k, m, l, n)
        assert R*((shear-m)/(bulk-k))**2/2 == expected_slope
        if midpoint_bound is not None:
            difference = 1/(bulk-k)-1/(Q(99, 70)-k)
            assert m + 1/(1/(shear-m)-R*difference/2) == midpoint_bound


def verify_rational_bound():
    f, X = sp.symbols("f X", positive=True)
    # Matrix (1,1), core (2,2), with f denoting the core fraction here.
    k, m, l, n = map(Q, (1, 1, 2, 2))
    a = 1/(k+m)
    R = coefficient(k, m, l, n)
    H = (l-k)*(k+m)/(l+m)
    gamma = H-R/(2/(n-m)+1/m+a)
    assert gamma == Q(2, 5)
    bulk = shifted(l, k, f, X)
    Tk = (1-f)*(a-1/(k+X))
    shear_endpoint = shifted(n, m, f, k*m/(k+2*m))
    Tm = R*Tk/(2*(1-gamma*Tk/(1-f)))
    floor = m+1/(1/(shear_endpoint-m)-Tm/f)
    z = 4*(X-1)/(X+2)
    b = shifted(2, 1, z, 1)
    old = shifted(2, 1, f, b/(b+2))
    diff = 12*f*(f-1)*(X-1)*(X-2)/(
        (5*X*f+22*f-17*X-46)*(11*X*f+34*f-35*X-70)
    )
    assert sp.factor(floor-old-diff) == 0
    at_example = {f: Q(1, 2), X: Q(6, 5)}
    assert tuple(expr.subs(at_example) for expr in (bulk, floor, old)) == (
        Q(38, 27), Q(302, 221), Q(179, 131),
    )
    for k, m, l, n, gamma, expected in [
        (1, 1, 2, 2, Q(2, 5), Q(89, 65)),
        (2, 2, 1, 1, -4, Q(113, 82)),
    ]:
        k, m, l, n = map(Q, (k, m, l, n))
        s = k*m/(k+2*m)
        Ks, Ms = shifted(k, l, Q(1, 2), m), shifted(m, n, Q(1, 2), s)
        tau = 1/(Ks-k)-1/(Q(99, 70)-k)
        Tm = coefficient(k, m, l, n)*tau/(2*(1-gamma*tau))
        assert m+1/(1/(Ms-m)-Tm) == expected

    # Recover the published Cherkaev–Gibiansky curve in the complementary family.
    e = sp.symbols("epsilon", positive=True)
    k, m, l, n = e, sp.S.One, sp.S.One, e
    R = (l-k)*(l+n)*(k*m+k*n+2*m*n)/((l+m)*(n-m)*(l*m+l*n+2*m*n))
    a = 1/(k+m)
    gamma = (l-k)*(k+m)/(l+m)-R/(2/(n-m)+1/m+a)
    T = a-1/(k+X)
    Y = 1/(1/(m+k*m/(k+2*m))-R*T/(2*(1-gamma*T)))-m
    published = e*(X*(e-1)+5*e+3)/(X*(3*e**2+9*e+4)+3*e**2+5*e)
    assert sp.factor(Y-published) == 0


def verify_infinite_moduli():
    n = sp.symbols("n", positive=True)
    k, m, l, f = Q(2), Q(1), Q(1), Q(1, 2)
    Ks = shifted(k, l, f, m)
    Ms = shifted(m, n, f, k*m/(k+2*m))
    slope = coefficient(k, m, l, n)*((Ms-m)/(Ks-k))**2/2
    assert (Ks, Ms.limit(n, sp.oo), slope.limit(n, sp.oo)) == (
        Q(7, 5), Q(5, 2), -Q(75, 16),
    )
    a, v, delta, f, m, l = sp.symbols("a v delta f m l", positive=True)
    # a=1/(k+m), v=1/(n-m). Check the actual smoothed middle inverse.
    d2 = v+1/m-(1/m-a)*delta/2
    first = v+a+(1/m-a)*delta/2
    h = -(l+m)*a**2/(1-(l+m)*a)
    change = sp.Matrix([[0, 0, a], [0, 0, 0], [a, 0, 0]])
    J = change*sp.diag(1/h, 1/first, 1/d2)*change
    assert sp.factor(J[1, 1]+J[2, 2]+(1-(l+m)*a)/(l+m)) == 0
    assert sp.factor(J[0, 0]-a*a/d2) == 0
    k = 1/a-m
    bulk_diff = (1-f)/(1/(l-k)+f*a)
    shear_diff = (1-f)/(v+f*(a+1/m)/2)
    ratio = sp.cancel((shear_diff/bulk_diff)**2*(J[1, 1]+J[2, 2])/(2*J[0, 0]))
    numerator, denominator = ratio.as_numer_denom()
    origin = {a: 0, v: 0}
    assert sp.factor(denominator.subs(origin)) != 0
    expected = -2*(1-f)**2*m*(1-delta/2)/(f*f*(l+m))
    assert sp.factor(numerator.subs(origin)/denominator.subs(origin)-expected) == 0
    assert expected.subs({delta: 0, l: 1, m: 1, f: Q(1, 2)}) == -1


def verify_attained_intervals():
    from verify_planar_branch_laminates import bulk_edge_grain

    half, K = Q(1, 2), Q(99, 70)
    for first, second, target_lower, target_upper in [
        ((1, 1), (2, 2), Q(1370478, 10**6), Q(1375943, 10**6)),
        ((2, 1), (1, 2), Q(1369907, 10**6), Q(1375193, 10**6)),
    ]:
        edges = []
        for matrix, core in [(first, second), (second, first)]:
            k, m = map(Q, matrix)
            l, n = map(Q, core)
            grain = bulk_edge_grain((k, m), (l, n), half)
            bulk, a, b = grain.diagonal()
            square = bulk/(sp.sqrt((1+bulk/a)*(1+bulk/b))-1)
            shear = shifted(m, n, half, k*m/(k+2*m))
            edges.append((bulk, min(square, shear), max(square, shear)))
        left, right = edges
        assert left[0] < K < right[0]
        for i, target in [(1, target_lower), (2, target_upper)]:
            attained = []
            for end in edges:
                h = end[i]
                weight = (1/(K+h)-1/(right[0]+h))/(1/(left[0]+h)-1/(right[0]+h))
                attained.append(shifted(left[i], right[i], weight, end[0]*h/(end[0]+2*h)))
            if i == 1:
                assert min(attained) < target
            else:
                assert max(attained) > target


def jumps(direction):
    x, y = direction
    return sp.Matrix([[1, 0], [x, -y], [y, x]])


def layer(first, second, weight, direction):
    W = jumps(direction)
    difference = first-second
    projection = W*(W.T*((1-weight)*first+weight*second)*W).inv()*W.T
    stiffness = weight*first+(1-weight)*second-weight*(1-weight)*difference*projection*difference
    concentration = sp.eye(3)-(1-weight)*projection*difference
    return stiffness, concentration


def verify_localized_perturbation():
    # The two angular quartets are closed under quarter turns in q.
    directions = [(1, 0), (-1, 0), (0, 1), (0, -1),
                  (Q(3, 5), Q(4, 5)), (-Q(4, 5), Q(3, 5)),
                  (-Q(3, 5), -Q(4, 5)), (Q(4, 5), -Q(3, 5))]
    moment_table = sp.Matrix([[1, x, y, x*x-y*y, 2*x*y] for x, y in directions])
    assert moment_table.rank() == 5
    matrix = sp.diag(2, 1, 1)
    inv_contrast = sp.diag(-1, 1, 1)
    greens = []
    for direction in directions:
        W = jumps(direction)
        greens.append(W*(W.T*matrix*W).inv()*W.T)

    def inverse_law(masses):
        return inv_contrast+sum((w*g for w, g in zip(masses, greens)), sp.zeros(3))

    def grain(masses):
        return matrix+(1-sum(masses))*inverse_law(masses).inv()

    root = [Q(1, 16)]*8
    target = [Q(13, 32), Q(13, 32)]+[Q(1, 96)]*6
    s = sum(target)
    assert s == Q(7, 8)
    assert grain(root) == sp.diag(Q(7, 5), Q(11, 8), Q(11, 8))
    current = root[:]
    steps = []
    for i in sorted(range(8), key=lambda j: target[j]-root[j]):
        if target[i] == current[i]:
            continue
        room = min(current[i], 1-sum(current))/2
        other, next_masses = current[:], current[:]
        other[i] -= sp.sign(target[i]-current[i])*room
        next_masses[i] = target[i]
        weight = (current[i]-other[i])/(target[i]-other[i])
        assert 0 < weight < 1 and max(sum(other), sum(next_masses)) < 1
        assert min(other+next_masses) > 0
        steps.append((current, other, weight, directions[i]))
        current = next_masses
    assert current == target

    # Perturbing the two transverse normals in opposite directions changes
    # only the hydrostatic/second-shear coupling.
    amplitude = Q(1, 500)
    plus, minus = target[:], target[:]
    for i, sign in [(2, 1), (3, -1)]:
        plus[i] += sign*amplitude
        minus[i] -= sign*amplitude
    assert min(plus+minus) > 0
    A = inverse_law(target)
    change = (inverse_law(plus)-A)/amplitude
    curvature = change*(A+(1-s)*greens[0]).inv()*change
    perturbed, _ = layer(grain(plus), grain(minus), Q(1, 2), directions[0])
    assert perturbed == matrix+(1-s)*(A-amplitude**2*curvature).inv()

    material = grain(target)
    derivative = (1-s)*A.inv()*curvature*A.inv()
    volume = sp.S.One
    for parent, other, weight, direction in reversed(steps):
        material, concentration = layer(material, grain(other), weight, direction)
        assert material == grain(parent)
        derivative = weight*concentration.T*derivative*concentration
        volume *= weight
    initial = inverse_law(root).inv()
    assert derivative == volume*(1-s)*initial*curvature*initial


def verify_planar_matrix_tangents():
    verify_coefficients()
    verify_examples()
    verify_rational_bound()
    verify_infinite_moduli()
    verify_attained_intervals()
    verify_localized_perturbation()
    print("Both planar endpoint slopes, the rational bounds, the localized layers and the stiff limits pass.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_matrix_tangents()
