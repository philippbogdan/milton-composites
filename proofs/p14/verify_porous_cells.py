"""Exact algebra of the three-dimensional pressure measurements and slab stresses."""

import sympy as sp


def check_collar_fields():
    x, y = sp.symbols("x y", real=True)
    q, sxx, sxy, syy, sxz, syz = sp.symbols("q sxx sxy syy sxz syz")
    chi = sp.Function("chi")(x, y)
    rotation = sp.Matrix([[0, -1], [1, 0]])
    target = sp.Matrix([[sxx, sxy], [sxy, syy]])
    coord = sp.Matrix([x, y])
    pressure_change = rotation.T*(q*sp.eye(2)-target)*rotation
    phi = (coord.T*pressure_change*coord)[0]/2
    tangent = target+rotation*sp.hessian(chi*phi, (x, y))*rotation.T
    assert tangent == tangent.T
    original_shear = sp.Matrix([sxz, syz])
    psi = (rotation.T*original_shear).dot(coord)
    stream = (1-chi)*psi
    shear = rotation*sp.Matrix([stream.diff(x), stream.diff(y)])
    # Normal stress is independent of the normal coordinate, even at a lateral jump.
    divergence = [tangent[i, 0].diff(x)+tangent[i, 1].diff(y) for i in range(2)]
    divergence.append(shear[0].diff(x)+shear[1].diff(y))
    assert all(sp.expand(value) == 0 for value in divergence)
    for cut, expected_tangent, expected_shear in ((0, target, original_shear),
                                                   (1, q*sp.eye(2), sp.zeros(2, 1))):
        assert (tangent.subs(chi, cut).doit()-expected_tangent).applyfunc(sp.expand).is_zero_matrix
        assert (shear.subs(chi, cut).doit()-expected_shear).applyfunc(sp.expand).is_zero_matrix


def check_sections_and_cube():
    n, side, radius_ratio = sp.symbols("N l gamma", positive=True)
    pitch = side/n
    area = sp.factor(n**2*sp.pi*(radius_ratio*pitch)**2)
    assert area == sp.pi*radius_ratio**2*side**2
    diag = sp.symbols("p0:3")
    s12, s13, s23 = sp.symbols("s12 s13 s23")
    off_diag = sp.Matrix([[0, s12, s13], [s12, 0, s23], [s13, s23, 0]])
    stress = off_diag+sp.diag(*diag)
    pressures = [entry/area for entry in diag]
    central = sp.diag(*pressures)
    expected_face = off_diag+sp.diag(*diag)/side**2
    normals = list(sp.eye(3).columnspace())
    r = sp.Symbol("r", positive=True)
    moment = sp.zeros(3, 1)
    dilation_work = 0
    for i, axis in enumerate(normals):
        assert central*axis == pressures[i]*axis
        section = off_diag*axis+area*pressures[i]*axis
        smaller_face = off_diag*axis+(area/side**2)*pressures[i]*axis
        assert section == stress*axis
        assert (smaller_face-expected_face*axis).applyfunc(sp.cancel).is_zero_matrix
        for sign in (-1, 1):
            traction = pressures[i]*sign*axis
            face_center = sign*r*axis/2
            moment += r**2*face_center.cross(traction)
            dilation_work += r**2*face_center.dot(traction)
    assert moment.is_zero_matrix and sp.cancel(dilation_work-r**3*stress.trace()/area) == 0
    equations = [diag[i]-area*sp.Symbol(f"q{i}") for i in range(3)]
    pressure_variables = sp.symbols("q0:3")
    matrix = sp.linear_eq_to_matrix([*equations, sum(pressure_variables)],
                                    [*diag, s12, s13, s23, *pressure_variables])[0]
    projected = sp.Matrix.hstack(*matrix.nullspace())[:6, :]
    assert projected.rank() == 5
    assert (sp.Matrix([[1, 1, 1, 0, 0, 0]])*projected).applyfunc(sp.factor).is_zero_matrix


def verify_porous_cells():
    check_collar_fields()
    check_sections_and_cube()
    half = sp.Rational(1, 2)
    b, s = sp.Rational(4, 3), sp.Rational(17, 18)
    assert half*b/(b+1-half) == sp.Rational(4, 11)
    assert half*s/(s+1-half) == sp.Rational(17, 52)
    k, m, f = sp.symbols("k m f", positive=True)
    beta, shift = 4*m/3, m*(9*k+8*m)/(6*(k+2*m))
    bulk = f*k*beta/(beta+(1-f)*k)
    shear = f*m*shift/(shift+(1-f)*m)
    assert sp.cancel(sp.limit(bulk, k, sp.oo)-4*f*m/(3*(1-f))) == 0
    assert sp.cancel(sp.limit(shear, k, sp.oo)-3*f*m/(5-2*f)) == 0
    print("The traction formulas, mean-area identities and cube-face virtual work are verified.")
    print("The 3D solid–void rectangle at half of solid (1,1) ends at bulk 4/11 and shear 17/52.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_porous_cells()
