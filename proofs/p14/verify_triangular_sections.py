"""Exact geometry, primal/dual trial energies and finite shear sections."""

import sympy as sp


def verify_triangular_sections():
    f, k, l, m, n = sp.symbols("f k l m n", positive=True)
    p = 1-f
    half, root = sp.S.Half, sp.sqrt(3)
    tangents = [sp.Matrix([1, 0]), sp.Matrix([half, root/2]), sp.Matrix([-half, root/2])]
    rotation = sp.Matrix([[0, -1], [1, 0]])
    dyads = [t*t.T for t in tangents]
    identity = sp.eye(2)
    assert sum(dyads, sp.zeros(2)) == 3*identity/2
    x, y = sp.symbols("x y", real=True)
    load = sp.Matrix([[x, y], [y, -x]])
    norm = sp.trace(load*load)

    # One original up/down pair has two triangles, three rectangles and one hexagon.
    cell = root/2
    triangle = p**2*root/4
    rectangle = p*f/root
    hexagon = 3*root*(f/root)**2/2
    assert sp.expand(2*triangle+3*rectangle+hexagon-cell) == 0
    assert sp.factor((2*triangle+3*rectangle/2)/cell-p) == 0
    band = 2*f/3
    assert sp.factor(rectangle/cell-p*band) == 0
    normals = [rotation*t for t in tangents]
    reciprocal = [2*N/root for N in normals]
    lattice = sp.Matrix([[1, half], [0, root/2]])
    for i, row in enumerate(reciprocal):
        for other in reciprocal[i+1:]:
            coordinates = sp.Matrix.vstack(row.T, other.T)*lattice
            assert all(entry.is_Integer for entry in coordinates)
            assert abs(coordinates.det()) == 1
    stress_mean = 2*triangle*identity/p
    for t, N in zip(tangents, normals):
        wall = N*N.T/p
        assert (identity/p-wall)*N == sp.zeros(2, 1)
        assert wall*t == sp.zeros(2, 1)
        assert sp.simplify((2*wall).trace()-2/p) == 0
        stress_mean += rectangle*wall
    assert sp.simplify(stress_mean-cell*identity) == sp.zeros(2)

    strain_modes = [(t*N.T+N*t.T)/2 for t, N in zip(tangents, normals)]
    stress_devs = [P-identity/2 for P in dyads]
    for modes in [strain_modes, stress_devs]:
        coeffs = [4*sp.trace(mode*load)/3 for mode in modes]
        assert sp.simplify(sum((d*mode for d, mode in zip(coeffs, modes)), sp.zeros(2))-load) == sp.zeros(2)
        assert sp.simplify(sum(d**2 for d in coeffs)-4*norm/3) == 0
        assert all(sp.trace(mode**2) == half for mode in modes)
    assert sp.simplify(sum(4*sp.trace(J*load)/3 for J in stress_devs)) == 0

    covar = sp.Rational(2, 3)*(1/band-1)
    cost_strain = 1+covar+sp.Rational(2, 3)*p/band
    assert sp.factor(cost_strain-(2/f-sp.Rational(2, 3))) == 0
    b_stress = 2*p/3
    cov_stress = sp.Rational(2, 3)*(1/b_stress-1)
    cost_stress = ((1+cov_stress)/m+cov_stress/k
                   +4*f/(3*b_stress)*(1/l+1/(2*m)-1/(2*k)))
    A = (1/m+1/k)/3+2*f/p*(1/m+1/l)
    assert sp.factor(cost_stress-(1/m+A)) == 0
    for t, N, P in zip(tangents, normals, dyads):
        hard, soft = P-N*N.T, identity
        assert (hard-soft)*t == sp.zeros(2, 1)
        assert (hard+soft)/2 == P

    def shifted(u, v, shift):
        return 1/(f/(u+shift)+p/(v+shift))-shift

    voigt = p*m+f*n
    strain_bound = voigt-(voigt-n)**2/(voigt-2*n+n*cost_strain)
    low = shifted(n, m, n*(1+f/(3*p)))
    assert sp.factor(strain_bound-low) == 0
    B = f*(1/n-1/m)
    high = 1/(1/m+A*B/(A+B))
    assert sp.factor(sp.limit(low/n, n, 0)-(2/f-sp.Rational(2, 3))) == 0
    min_bulk, max_bulk = shifted(l, k, n), shifted(l, k, m)
    high_matrix = shifted(n, m, k*m/(k+2*m))
    for denominator, expected in [
        (8, [(3, 10), (61, 201), (19, 28), (5, 7)]),
        (20, [(51, 355), (97, 477), (43, 64), (5, 7)]),
        (300, [(751, 68325), (937, 6917), (603, 904), (5, 7)]),
    ]:
        data = {k: 1, m: 1, l: half, f: half, n: sp.Rational(1, denominator)}
        numbers = [low.subs(data), min(high.subs(data), high_matrix.subs(data)),
                   min_bulk.subs(data), max_bulk.subs(data)]
        assert numbers == [sp.Rational(*pair) for pair in expected]
        assert numbers[0] < numbers[1]

    diagonal = (m+n)/2-(m-n)**2/(2*(k+l+m+n))
    shear = 2*m*n/(m+n)
    V = p**2*m+f**2*n+f*p*(diagonal+shear)
    J = n+p*(shear-n)
    T = 4*n/3+p*shear/f
    data = {k: 1, m: 1, l: half, f: half, n: sp.Rational(1, 7)}
    refined = ((V*T-J**2)/(V-2*J+T)).subs(data)
    assert refined == sp.Rational(14134, 43855)
    assert shifted(n, m, l*n/(l+2*n)).subs(data) < refined < high.subs(data)
    assert sp.Rational(29, 89) == high.subs(data) < high_matrix.subs(data)
    assert min_bulk.subs(data) == sp.Rational(17, 25)

    tau = sp.Symbol("tau", positive=True)
    a = (k+m)/(3*k)
    limit_low = 2*m*tau/(1+2*tau)
    limit_high = m*(1+a*tau)/(1+a*(1+tau))
    for quantity, limit in [(low, limit_low), (shifted(n, m, k*n/(k+2*n)), limit_low),
                            (high, limit_high)]:
        assert sp.factor(sp.limit(quantity.subs(n, m*f*tau), f, 0)-limit) == 0
    assert sp.factor((limit_high-limit_low)*(1+2*tau)*(1+a*(1+tau))/m-(1-a*tau)) == 0
    print("Triangular cells certify the shear trials, finite full bulk sections and dilute crossover.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_triangular_sections()
