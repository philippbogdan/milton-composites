"""Exact checks for the two planar linkage networks and their scaling."""

import sympy as sp


def verify_assembled_linkages():
    """Keep separate translations and rotations for all intermediate crossbars."""
    x, y, z, omega = sp.symbols("x y z omega")
    strain = sp.Matrix([[x, y], [y, z]])
    quarter_turn = sp.Matrix([[0, -1], [1, 0]])
    dilation_mode = sp.Matrix([1, 0, 1, 1])
    shear_modes = sp.Matrix([[1, 0], [0, 1], [-1, 0], [1, 1]])
    for links, modes in (
        ((((1, 0), 1), ((0, 1), 1), ((1, -1), 1)), dilation_mode),
        ((((1, 0), 1), ((1, -1), -1)), shear_modes),
    ):
        internal, equations = [], []
        for i, (edge, c) in enumerate(links):
            d = sp.Matrix(edge)
            t = quarter_turn*d
            centers = [j*d/3 for j in range(4)]
            motions = [(sp.zeros(2, 1), omega)]
            for j in (1, 2):
                v = sp.symbols(f"a{i}{j} b{i}{j} w{i}{j}")
                internal.extend(v)
                motions.append((sp.Matrix(v[:2]), v[2]))
            motions.append((strain*d, omega))
            for j in range(3):
                p, q = centers[j:j+2]
                (a, alpha), (b, beta) = motions[j:j+2]
                for shift in (sp.Rational(-2, 3), sp.Rational(2, 3)):
                    start = p+shift*t
                    end = q+(shift+sp.Rational(1, 3*c))*t
                    move_a = a+alpha*quarter_turn*(start-p)
                    move_b = b+beta*quarter_turn*(end-q)
                    equations.append((end-start).dot(move_b-move_a))
        coefficients = sp.linear_eq_to_matrix(equations, [x, y, z, omega, *internal])[0]
        full_kernel = sp.Matrix.hstack(*coefficients.nullspace())
        macro = full_kernel[:4, :]
        assert macro.rank() == modes.rank() == macro.row_join(modes).rank()


def verify_spatial_links():
    basis = sp.Matrix([[1, 1, 1], [0, 1, 0], [0, 0, 1]])
    reciprocal = basis.inv().T
    cross = sp.Matrix.vstack(*[basis[:, i].cross(reciprocal[:, i]).T for i in range(3)])
    assert cross.rank() == 2 and sp.ones(1, 3)*cross == sp.zeros(1, 3)
    assert reciprocal*basis.T == sp.eye(3)
    axes = [sp.eye(3)[:, i] for i in range(3)]
    for i in range(3):
        d, v = basis[:, i], reciprocal[:, i]
        tangents = [d.cross(a) for a in axes]
        rotation_rows = sp.Matrix.vstack(*[t.cross(v).T for t in tangents])
        assert rotation_rows.rank() == 2 and rotation_rows*v == sp.zeros(3, 1)

    contrast = sp.symbols("contrast", positive=True)
    h, width = contrast**(-sp.Rational(1, 18)), contrast**(-sp.Rational(1, 6))
    pin = sp.sqrt(contrast)
    assert pin*width**3 == 1
    assert sp.simplify((width**-4/contrast+1/(width*pin))*h**-4-2*h**2) == 0


def verify_planar_links():
    x, y, z, omega = sp.symbols("x y z omega", real=True)
    strain = sp.Matrix([[x, y], [y, z]])
    quarter_turn = sp.Matrix([[0, -1], [1, 0]])
    lattice_edges = ((1, 0), (0, 1), (1, -1), (1, -1))
    inclinations = (1, 1, 1, -1)
    required = []
    step, first, second, w0, w1 = sp.symbols("h first second w0 w1", real=True)
    for edge, c in zip(lattice_edges, inclinations):
        d = sp.Matrix(edge)
        n = d / sp.sqrt(d.dot(d))
        t = quarter_turn*n
        v = t+c*n
        spin = sp.expand(t.dot(strain*n) + c*n.dot(strain*n))
        required.append(spin)
        assert sp.expand(v.dot((strain-spin*quarter_turn)*n)) == 0

        # Separate the two axial equations at different attachments on one crossbar.
        attachment = first*t
        other = step*n+(first+step/c)*t
        residual = v.dot(w1*quarter_turn*other-w0*quarter_turn*attachment)
        difference = residual.subs(first, second)-residual
        assert sp.expand(difference + c*(second-first)*(w1-w0)) == 0
        assert v.dot(t) == 1 and v.dot(n) == c

    assert required == [x+y, z-y, x-y, y-z]
    fields = (x, y, z, omega)
    dilation = sp.linear_eq_to_matrix([expr-omega for expr in required[:3]], fields)[0]
    shears = sp.linear_eq_to_matrix([required[0]-omega, required[3]-omega], fields)[0]
    dilation_mode = sp.Matrix([1, 0, 1, 1])
    shear_modes = sp.Matrix([[1, 0], [0, 1], [-1, 0], [1, 1]])
    assert dilation.rank() == 3 and dilation*dilation_mode == sp.zeros(3, 1)
    assert shears.rank() == shear_modes.rank() == 2
    assert shears*shear_modes == sp.zeros(2)

    f, v, local = sp.symbols("f v local")
    g = (f-local)/(1-v)
    assert sp.cancel((1-v)*g+local-f) == 0
    k, m = sp.symbols("k m", positive=True)
    floor_bulk = (k+(1-f)*m)/f
    floor_shear = (m+(1-f)*k*m/(k+2*m))/f
    example = {k: 1, m: 1, f: sp.Rational(1, 2)}
    assert floor_bulk.subs(example) == 3
    assert floor_shear.subs(example) == sp.Rational(7, 3)
    contrast = sp.symbols("contrast", positive=True)
    h = contrast**(-sp.Rational(1, 10))
    pin = contrast**sp.Rational(2, 5)
    width = contrast**(-sp.Rational(1, 5))
    error = width**(-sp.Rational(3, 2))/sp.sqrt(contrast) + 1/sp.sqrt(pin)
    assert pin*width**2 == 1
    assert sp.simplify(error**2/h**3 - 4*h) == 0
    verify_assembled_linkages()
    verify_spatial_links()
    print("Both planar rigid networks give exactly their prescribed strain spaces, with floors 3 and 7/3 in the example.")
    print("The assembled hinge equations and the spatial reciprocal-basis network pass the exact checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_links()
