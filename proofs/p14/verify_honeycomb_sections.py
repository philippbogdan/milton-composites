"""Exact moments, interface trials and finite bulk sections for the honeycomb."""

import sympy as sp

from verify_bounds import Q, inner, shifted_mean
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left - right) == 0


def check_hydrostatic_certificate():
    p, u, v, w, a = sp.symbols("p u v w a", positive=True)
    phi = 1-p
    energy = p*u*(a+(1-a)/p)**2 + phi*v*a**2 + w*phi*(1-a)**2/p
    optimum = -sp.diff(energy, a).subs(a, 0)/sp.diff(energy, a, 2)
    equal(energy.subs(a, optimum), shifted_mean(u, v, p, w))
    equal(shifted_mean(1/u, 1/v, p, 1/w)*shifted_mean(u, v, p, w), 1)

    x, y, limit = sp.symbols("x y T", positive=True)
    n1, n2 = sp.eye(2)[:, 0], sp.eye(2)[:, 1]
    first, second = sp.diag(limit, 0), sp.diag(x, limit-x)
    layer = sp.diag(x, 0)
    assert first*n2 == sp.zeros(2, 1) and (second-layer)*n1 == sp.zeros(2, 1)
    assert first.trace() == second.trace() == limit
    ratio = y/(limit-x)
    assert ((1-ratio)*layer + ratio*second - sp.diag(x, y)).applyfunc(sp.cancel).is_zero_matrix
    equal((1-ratio)*x/limit + ratio, (x+y)/limit)
    equal(ratio*second.det(), x*y)
    # A traction-continuous stress jump has a compatible cofactor jump.
    equal(n1.dot(first.adjugate()*n1), 0)
    equal(n2.dot((second-layer).adjugate()*n2), 0)


def check_lattice_and_loads():
    root = sp.sqrt(3)
    normals = [sp.Matrix([1, 0]), sp.Matrix([1, root])/2, sp.Matrix([-1, root])/2]
    J = sp.Matrix([[0, -1], [1, 0]])
    P = [n*n.T for n in normals]
    D = [(n*(J*n).T+(J*n)*n.T)/2 for n in normals]
    assert sum(P, sp.zeros(2))*root/(3*root/2) == sp.eye(2)
    assert normals[0]-normals[1]+normals[2] == sp.zeros(2, 1)
    # The three transverse phases define primitive pairs on the center lattice.
    periods = sp.Matrix([[root, root/2], [0, Q(3, 2)]])
    coordinates = sp.Matrix.vstack(*[(J*n).T*periods/Q(3, 2) for n in normals])
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        assert abs(coordinates[[i, j], :].det()) == 1
    e, t = sp.symbols("e t", real=True)
    F = sp.Matrix([[e, t], [t, -e]])
    for tensors in [P, D]:
        coeffs = [Q(4, 3)*inner(F, A) for A in tensors]
        assert (sum((v*A for v, A in zip(coeffs, tensors)), sp.zeros(2))-F).applyfunc(sp.expand).is_zero_matrix
        equal(sum(v**2 for v in coeffs), Q(4, 3)*inner(F, F))

    R, width = Q(5, 12), Q(1, 12)
    assert R+width == Q(1, 2) and 4*width/3 == Q(1, 9)
    # The classical rational lower bound for pi suffices for both margins.
    assert 9*root < 5*Q(333, 106) and 18*root < 10*Q(333, 106)
    p = sp.symbols("p", positive=True)
    theta = sp.symbols("theta", real=True)
    integrated_chord = sp.integrate(sp.cos(theta)**2, (theta, -sp.pi/2, sp.pi/2))
    equal((p*root/(sp.pi*R))*R*integrated_chord/root, p/2)


def check_band_energies():
    g, q, kA, kB, mB = sp.symbols("g q k_A k_B m_B", positive=True)
    qA = q*sp.eye(2)
    qB = q*sp.diag(1, -g/(1-g))
    axial = q*sp.diag(1, 0)
    assert (qA-qB)[:, 0] == sp.zeros(2, 1)
    assert (g*qA+(1-g)*qB-axial).applyfunc(sp.cancel).is_zero_matrix
    pressure, deviator = qB.trace()/2, (qB[0, 0]-qB[1, 1])/2
    actual_cost = g*q**2/kA+(1-g)*(pressure**2/kB+deviator**2/mB)
    baseline = q**2*(1/kB+1/mB)/4
    increment = g/kA+g*(4*g-3)/(4*(1-g)*kB)+g/(4*(1-g)*mB)
    equal(actual_cost-baseline, q**2*increment)
    cap = g/kA-g/(4*kB)+3*g/(4*mB)
    equal(cap-increment, g*(2-3*g)*(1/kB+1/mB)/(4*(1-g)))

    p, b = sp.symbols("p b", positive=True)
    band_pressure = (1/b-1)/3
    band_deviator = Q(1, 2)+band_pressure
    stress_cap = band_pressure/kB+band_deviator/mB+Q(4, 3)/b*cap.subs(g, p/2)
    equal(stress_cap.subs(b, Q(1, 9)), 6*p/kA+(Q(8, 3)-3*p/2)/kB+(Q(19, 6)+9*p/2)/mB)
    strain_cap = 1+Q(2, 3)*(1/b-1)+Q(2, 3)/b*3*p/2
    equal(strain_cap.subs(b, Q(1, 9)), Q(19, 3)+9*p)
    assert strain_cap.subs({b: Q(1, 9), p: Q(1, 2)}) == Q(65, 6)
    assert stress_cap.subs({b: Q(1, 9), p: Q(1, 2), kA: Q(1, 2), kB: 1, mB: 1}) == Q(40, 3)


def check_fractions_and_sections():
    x, y, s, p, u = sp.symbols("x y s p u", positive=True)
    inner_bulk = shifted_mean(x, y, p, s)
    equal(shifted_mean(x, inner_bulk, u, s), shifted_mean(x, y, p+u-p*u, s))
    for delta, low_bulk, low_shear in [
        (Q(1, 300), Q(603, 904), Q(13, 360)),
        (Q(1, 10**6), Q(2000003, 3000004), Q(13, 1200000)),
    ]:
        half = Q(1, 2)
        assert shifted_mean(1, half, half, delta) == low_bulk
        assert shifted_mean(1, half, half, 1) == Q(5, 7)
        assert Q(65, 6)*delta == low_shear < Q(3, 80)
        lower_matrix = shifted_mean(1, delta, half, shear_shift(2, half, delta))
        upper_matrix = shifted_mean(1, delta, half, shear_shift(2, 1, sp.Integer(1)))
        assert lower_matrix < low_shear < Q(3, 80) < upper_matrix


def verify_honeycomb_sections():
    check_hydrostatic_certificate()
    check_lattice_and_loads()
    check_band_energies()
    check_fractions_and_sections()
    print("Planar honeycomb tractions, cofactor strains, strip moments and local energy bounds pass.")
    print("At shear contrast 300, both sharp bulk endpoints 603/904 and 5/7 bracket every certified section.")


if __name__ == "__main__":
    verify_honeycomb_sections()
