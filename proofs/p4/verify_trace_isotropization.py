"""Exact layer identities for trace isotropization and the four-pole obstruction."""

import sympy as sp


def layer(first, second, normal, fraction):
    flux_jump = (first-second)*normal
    normal_entry = (normal.T*((1-fraction)*first+fraction*second)*normal)[0]
    result = fraction*first + (1-fraction)*second
    result -= fraction*(1-fraction)*flux_jump*flux_jump.T/normal_entry
    return result.applyfunc(sp.cancel)


def isotropic_layers():
    a, b, c, d, e, g = sp.symbols('a b c d e g')
    K = sp.Matrix([[a, b, c], [b, d, e], [c, e, g]])
    identity = sp.eye(3)
    u, v, w = [identity[:, i] for i in range(3)]
    half = sp.Rational(1, 2)
    reflection = identity-2*u*u.T
    first = layer(K, reflection*K*reflection.T, v, half)
    expected = (K+reflection*K*reflection.T)/2 - b**2/d*u*u.T
    assert (first-expected).applyfunc(sp.cancel).is_zero_matrix
    turn = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    uniaxial = layer(first, turn*first*turn.T, u, half)
    swap_uv = identity[:, [1, 0, 2]]
    swap_vw = identity[:, [0, 2, 1]]
    second = layer(uniaxial, swap_uv*uniaxial*swap_uv.T, w, sp.Rational(1, 3))
    final = layer(second, swap_vw*second*swap_vw.T, u, half)
    target = (K.trace()-b**2/d)/3
    assert (final-target*identity).applyfunc(sp.cancel).is_zero_matrix


def four_pole_obstruction():
    z = sp.symbols('z')
    identity = sp.eye(3)
    tensor = z*identity
    phases = [1, z, 1, z]
    normals = [[1, 0, 0], [0, 1, 0], [1, 1, 0], [1, 1, 1]]
    for phase, direction in zip(phases, normals):
        tensor = layer(tensor, phase*identity, sp.Matrix(direction), sp.Rational(1, 2))

    target = sp.cancel(tensor.trace()/3)
    denominator = sp.Poly(sp.denom(target), z)
    assert denominator.degree() == 4 and denominator.gcd(denominator.diff()).degree() == 0
    assert denominator.count_roots(-sp.oo, 0) == 4
    pairings = sp.Matrix([[tensor[0, 0]-tensor[2, 2], tensor[1, 1]-tensor[2, 2],
                           2*tensor[0, 1], 2*tensor[0, 2], 2*tensor[1, 2]]])
    data = sp.Matrix.vstack(*(pairings.subs(z, value) for value in [2, 3, 4, 5]))
    candidate = sp.Matrix([20, -10, 5, -34, 11])
    assert data.rank() == 4 and (data*candidate).is_zero_matrix
    a, b, c, d, e = candidate
    perpendicular = sp.Matrix([[a, c, d], [c, b, e], [d, e, -a-b]])
    assert perpendicular.det() == 7650
    assert sp.cancel((perpendicular*tensor).trace()) == 0
    h = sp.symbols('h')
    jets = [sp.series(entry.subs(z, 1+h), h, 0, 6).removeO() for entry in pairings]
    jet_data = sp.Matrix([[series.coeff(h, degree) for series in jets] for degree in range(2, 6)])
    assert jet_data.rank() == 4 and (jet_data*candidate).is_zero_matrix


if __name__ == '__main__':
    isotropic_layers()
    four_pole_obstruction()
    print('Four isotropizing layers, four negative poles and the nonsingular perpendicular verified.')
