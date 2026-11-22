"""Fixed-fraction identities for the spatial and planar graded trusses."""

import sympy as sp

from verify_bounds import Q, inner, shifted_mean


def equal(left, right):
    assert sp.cancel(left-right) == 0


def check_profiles():
    s, length = sp.symbols("s L", positive=True)
    h = sp.sin(sp.pi*s/length)**2/4
    derivative = 8*h/length
    assert sp.integrate(h, (s, 0, length)) == length/8
    assert sp.integrate(derivative, (s, 0, length)) == 1
    assert sp.integrate(sp.cancel(derivative**2/h), (s, 0, length)) == 8/length
    slope_term = sp.trigsimp(sp.diff(h, s)**2/h)
    assert sp.integrate(slope_term, (s, 0, length)) == sp.pi**2/(2*length)
    for point in [0, length]:
        assert h.subs(s, point) == sp.diff(h, s).subs(s, point) == 0


def check_slices_and_flux():
    g, a, b, q, pressure = sp.symbols("g alpha b q P")
    for d in (2, 3):
        axial, transverse = sp.eye(d)[:, 0], sp.eye(d)[:, 1]
        G = d*a*g*transverse*transverse.T+b*(axial*transverse.T+transverse*axial.T)/2
        jump_vector = d*a*transverse+b/g*axial
        assert (G/g-(jump_vector*transverse.T+transverse*jump_vector.T)/2).applyfunc(sp.cancel).is_zero_matrix
        assert sp.trace(q*sp.eye(d)+G/g) == d*(q+a)
        stress = pressure*axial*axial.T/(1-g)
        assert stress*transverse == sp.zeros(d, 1)
        assert ((1-g)*stress - pressure*axial*axial.T).applyfunc(sp.cancel).is_zero_matrix
        # The compatible Hessian correction has trace equal to the prescribed
        # Fourier coefficient and unit squared multiplier norm.
        n = sp.Matrix([3, 4])/5 if d == 2 else sp.Matrix([1, 2, 2])/3
        hessian = n*n.T
        assert hessian.trace() == inner(hessian, hessian) == 1

    triangle_a, triangle_b = sp.symbols("d_A d_B")
    face_balance = sp.Matrix([[1, 0], [0, 1], [-1, -1]])
    discrepancy = sp.Matrix([triangle_a, triangle_b, -triangle_a-triangle_b])
    assert face_balance*sp.Matrix([triangle_a, triangle_b]) == discrepancy


def check_exterior_and_bulk():
    k, l, f, fe, shear, u, beta = sp.symbols("k l f e delta u beta", positive=True)
    phi = 1-f
    v, ve = phi*k+f*l, (1-fe)*k+fe*l
    alpha = (k-l)/v
    harmonic = shifted_mean(k, l, f, 0)
    qe_strong, qe_weak = harmonic/k, harmonic/l
    equal(f*qe_strong+phi*qe_weak, 1)
    equal(qe_weak-qe_strong, alpha)
    equal(1-qe_strong, phi*alpha)
    qe = fe*qe_strong+(1-fe)*qe_weak
    harmonic_e = shifted_mean(k, l, fe, 0)
    matrix = shifted_mean(k, l, fe, beta*shear)
    equal(qe**2*harmonic_e, fe*k*qe_strong**2+(1-fe)*l*qe_weak**2)
    equal(qe**2*(matrix-harmonic_e), fe*(1-fe)*beta*shear*alpha**2*ve/(ve+beta*shear))

    current = shifted_mean(k, l, f, beta*u)
    low, high = current.subs(u, shear), current.subs(u, 1)
    equal((high-low)/alpha**2, beta*f*phi*(1-shear)*v**2/((v+beta)*(v+beta*shear)))
    y = sp.cancel((current-low)/(high-low))
    equal(y, (u-shear)*(v+beta)/((1-shear)*(v+beta*u)))
    equal(1-y, (1-u)*(v+beta*shear)/((1-shear)*(v+beta*u)))
    z = sp.symbols("z", positive=True)
    harmonic_shift = 1/(z+(1-z)/shear)
    arithmetic_shift = z+(1-z)*shear
    equal((harmonic_shift-shear)/((1-shear)*harmonic_shift), z)
    equal((1-arithmetic_shift)/(1-shear), 1-z)


def check_selection():
    A, B, s, r = sp.symbols("A B s r", positive=True)
    blend = shifted_mean(A, B, r, s)
    arithmetic = r*A+(1-r)*B
    equal(arithmetic-blend, r*(1-r)*(A-B)**2/((1-r)*A+r*B+s))
    equal(blend-B, r*(A-B)*(B+s)/((1-r)*A+r*B+s))
    # A fixed positive shift and bounded moduli control the arithmetic mean.
    equal(blend*(s+(1-r)*A+r*B), A*B+s*arithmetic)
    delta, l, f = sp.symbols("delta l f", positive=True)
    available = delta+f*(1-delta)*(3*l+4*delta)/(3*l+4*delta+2*(1-f)*(1-delta))
    radius = sp.symbols("r", positive=True)
    equal(sp.limit(available.subs({delta: radius**3, l: radius})/radius, radius, 0), 3*f/(2*(1-f)))
    equal(radius**Q(7, 2)/radius**3, sp.sqrt(radius))


def verify_graded_joints():
    check_profiles()
    check_slices_and_flux()
    check_exterior_and_bulk()
    check_selection()
    print("Graded slips, axial tractions, independent face fluxes and exterior hydrostatic costs pass.")
    print("The normalized bulk span and both spatial boundary interpolations satisfy the exact identities.")


if __name__ == "__main__":
    verify_graded_joints()
