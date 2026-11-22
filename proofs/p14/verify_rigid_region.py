"""Exact identities for the pressure and shear networks of the 3D rigid construction."""

import sympy as sp


def verify_rigid_region():
    directions = sp.Matrix([
        [1, 1, 1],
        [1, -1, -1],
        [-1, 1, -1],
        [-1, -1, 1],
    ])
    lattice = sp.Matrix.vstack(*(directions[0, :] - directions[i, :] for i in range(1, 4)))
    cell_volume = abs(lattice.det())
    length = sp.sqrt(3)
    normals = directions/length
    assert cell_volume == 16
    assert normals.T*sp.ones(4, 1) == sp.zeros(3, 1)
    assert normals.T*normals == sp.Rational(4, 3)*sp.eye(3)
    assert length/cell_volume*normals.T*normals == length/12*sp.eye(3)

    e11, e22, e12, e13, e23 = sp.symbols("e11 e22 e12 e13 e23")
    shear = sp.Matrix([[e11, e12, e13], [e12, e22, e23], [e13, e23, -e11-e22]])
    axial = (normals*shear*normals.T).diagonal().T
    offset = -3*length/4*normals.T*axial
    assert (normals*offset + length*axial).applyfunc(sp.expand) == sp.zeros(4, 1)
    for i in range(4):
        tangent = normals.row(i).T
        end_displacement = shear*directions.row(i).T + offset
        rotation = end_displacement*tangent.T - tangent*end_displacement.T
        assert rotation + rotation.T == sp.zeros(3)
        assert (rotation*tangent - end_displacement).applyfunc(sp.expand) == sp.zeros(3, 1)

    mean_stresses = []
    for axis in range(3):
        for sign in (1, -1):
            shift = sign*length*sp.eye(3)[:, axis]
            bars = directions + sp.ones(4, 1)*shift.T
            weights = (sp.ones(4, 1) - directions*shift)/4
            assert sum(weights) == 1
            assert (bars.T*weights).applyfunc(sp.expand) == sp.zeros(3, 1)
            stress = (bars.T*sp.diag(*weights)*bars).applyfunc(sp.expand)
            hx, hy, hz = shift
            mixed = sp.Matrix([[0, hz, hy], [hz, 0, hx], [hy, hx, 0]])
            assert stress == sp.eye(3) - shift*shift.T - mixed
            assert sp.trace(stress) == 0
            dilation_jumps = directions - sp.ones(4, 1)*shift.T
            axial_jumps = (bars*dilation_jumps.T).diagonal()
            assert axial_jumps.applyfunc(sp.expand) == sp.zeros(1, 4)
            mean_stresses.append(stress.reshape(9, 1))
    assert sp.Matrix.hstack(*mean_stresses).rank() == 5

    f, volume, r = sp.symbols("f v r", positive=True)
    fraction_matrix = (f - volume*r**3)/(1-volume)
    assert sp.cancel((1-volume)*fraction_matrix + volume*r**3 - f) == 0
    assert sp.limit(fraction_matrix.subs(volume, r**2), r, 0) == f
    k, m, g = sp.symbols("k m g", positive=True)
    bulk_shift = 4*m/3
    shear_shift = m*(9*k + 8*m)/(6*(k + 2*m))
    bulk = (k + (1-g)*bulk_shift)/g
    shear_modulus = (m + (1-g)*shear_shift)/g
    for modulus, material, shift in ((bulk, k, bulk_shift), (shear_modulus, m, shear_shift)):
        assert sp.cancel(r**3*modulus.subs(g, r**3) - (material + shift - r**3*shift)) == 0
    half_solid = {g: sp.Rational(1, 2), k: 1, m: 1}
    assert bulk.subs(half_solid) == sp.Rational(10, 3)
    assert shear_modulus.subs(half_solid) == sp.Rational(53, 18)
    log_contrast = sp.symbols("l", positive=True)
    contrast = sp.exp(log_contrast)
    radius = (contrast*log_contrast)**(-sp.Rational(1, 4))
    assert sp.simplify(contrast*radius**4 - 1/log_contrast) == 0
    assert sp.simplify(contrast*radius**2 - sp.sqrt(contrast/log_contrast)) == 0
    print("The pressure graph admits all five shear displacements. The shifted graphs span all five shear stresses and admit dilation.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_rigid_region()
