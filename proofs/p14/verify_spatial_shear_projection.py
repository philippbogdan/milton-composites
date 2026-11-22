"""Reference projections, five-load residual norms and spatial shear endpoints."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left-right) == 0


def check_projection():
    k, m = sp.symbols("k m", positive=True)
    length = k+4*m/3
    b = k/length
    normal = sp.Matrix([0, 0, 1])
    unit = sp.eye(3)
    basis = [sp.diag(-1, -1, 2)/sp.sqrt(6)]
    for i, j in [(0, 2), (1, 2), (0, 1)]:
        mode = sp.zeros(3)
        mode[i, j] = mode[j, i] = 1/sp.sqrt(2)
        basis.append(mode)
    basis.insert(3, sp.diag(1, -1, 0)/sp.sqrt(2))
    gram = sp.Matrix(5, 5, lambda i, j: (basis[i]*basis[j]).trace())
    assert gram == sp.eye(5)
    q = normal*normal.T-unit/3
    shear_columns, stress_columns = [], []
    for F in basis:
        velocity = (unit-normal*normal.T)*F*normal/m+normal*(q*F).trace()/length
        wave = (normal*velocity.T+velocity*normal.T)/2
        stress = F-2*m*wave-(k-2*m/3)*wave.trace()*unit
        projected_strain = 2*m*wave
        assert (stress*normal).applyfunc(sp.cancel).is_zero_matrix
        equal(stress.trace()/3, -b*(q*F).trace())
        equal(projected_strain.trace(), 2*m*(q*F).trace()/length)
        shear_columns.append(sp.Matrix([(z*projected_strain).trace() for z in basis]))
        stress_columns.append(sp.Matrix([(z*stress).trace() for z in basis]))
    strain_map = sp.Matrix.hstack(*shear_columns).applyfunc(sp.factor)
    stress_map = sp.Matrix.hstack(*stress_columns).applyfunc(sp.factor)
    assert (strain_map-sp.diag(1-b, 1, 1, 0, 0)).applyfunc(sp.cancel).is_zero_matrix
    assert (strain_map+stress_map-sp.eye(5)).applyfunc(sp.cancel).is_zero_matrix
    maps = [sp.Matrix(5, 5, lambda i, j: (basis[i]*(z*basis[j]+basis[j]*z)).trace()/2)
            for z in basis]
    for i, H in enumerate(maps):
        assert H.trace() == 0
        for j, G in enumerate(maps):
            assert (H*G).trace() == Q(7, 12)*int(i == j)
        equal((H*stress_map).trace(), (b-2)*(basis[i]*q).trace()/2)
        equal((H*strain_map).trace(), (2-b)*(basis[i]*q).trace()/2)

    denominator = (3*k+4*m)*(3*k+8*m)**2
    axial = sp.eye(5)[:, 0]
    cases = [
        (-sp.sqrt(Q(2, 3)), 2*k/(k+8*m/3),
         sp.diag(1/(1/(2*m)+Q(2, 3)/k), 0, 0, 2*m, 2*m),
         [8*k*m*(9*k+8*m)/(3*k+8*m)**2,
          k*m*(135*k**2+360*k*m+256*m**2)/denominator,
          4*k*m*(9*k**2+12*k*m+64*m**2)/denominator]),
        (sp.sqrt(Q(3, 2)), 4*m/(k+8*m/3),
         sp.diag(1/(2*m+3*k/2), 1/(2*m), 1/(2*m), 0, 0),
         [9*(k+2*m)/(3*k+8*m)**2,
          3*(9*k**2+57*k*m+64*m**2)/denominator,
          9*(3*k**2+30*k*m+56*m**2)/denominator]),
    ]
    for d, a, weight, values in cases:
        rows = [d*axial*sp.eye(5)[i, :]-a*H for i, H in enumerate(maps)]
        # Test the entire quadratic form, including every mixed entry.
        operator = sp.Matrix(5, 5, lambda i, j: (rows[i].T*weight*rows[j]).trace())
        expected = sp.diag(values[0], values[1], values[1], values[2], values[2])
        assert (operator-expected).applyfunc(sp.cancel).is_zero_matrix
    stress, strain = cases[0][-1], cases[1][-1]
    for i, gap in enumerate([27*k+40*m, 33*k+104*m]):
        equal(stress[i]-stress[i+1], 3*k**2*m*gap/denominator)
        equal(strain[i+1]-strain[i], 3*m*gap/denominator)


def check_baseline_and_limits():
    k, m, n, l, f, rho = sp.symbols("k m n l f rho", positive=True)
    phi = 1-f
    b = k/(k+4*m/3)
    M = shifted_mean(m, n, f, shear_shift(3, k, m))
    equal((1+phi/(f*(2+b)/5+n/(m-n)))/(2*m), 1/(2*M))
    equal(2*m*(1+phi/(f*(3-b)/5+m/(n-m))), 2*M)
    Cs = (8*k*m*(9*k+8*m)+42*m*k**2*rho)/(3*k+8*m)**2
    Ce = (9*(3*k**2+30*k*m+56*m**2)/(3*k+4*m)+42*m*rho)/(3*k+8*m)**2
    equal(Cs-k, k**2*(24*m-9*k+42*m*rho)/(3*k+8*m)**2)
    equal((k*Ce-1).subs(rho, 0),
          2*m*(45*k**2+60*k*m-128*m**2)/((3*k+4*m)*(3*k+8*m)**2))
    equal(sp.limit(k-1/Ce, k, sp.oo), (10+14*rho)*m/3)
    comparison = 42*k**2*m*(1+rho)/(3*k+8*m)**2
    equal(comparison-k*(k*Ce-1),
          k*m*(36*k**2+48*k*m+256*m**2)/((3*k+4*m)*(3*k+8*m)**2))
    equal(sp.limit(k+(3*k+8*m)**2/(24*m-9*k), k, 0), 8*m/3)
    threshold = (2*sp.sqrt(185)-10)/15
    equal(45*threshold**2+60*threshold-128, 0)
    half = Q(1, 2)
    assert sp.limit(shifted_mean(6, l, half, 0), l, sp.oo) == 12
    assert sp.limit(shifted_mean(6, l, half, Q(4, 3)), l, sp.oo) == Q(40, 3)
    assert shifted_mean(1, 0, half, shear_shift(3, Q(6), Q(1))) == Q(31, 86)
    assert shifted_mean(1, 0, half, Q(4, 3)) == Q(4, 11)
    assert sp.limit(shifted_mean(1, n, half, shear_shift(3, Q(1), Q(1))), n, sp.oo) == Q(53, 18)


def check_finite_comparison():
    k, m, l, n = Q(4), Q(1), Q(100), Q(1, 100)
    f = phi = Q(1, 2)
    z, u = Q(19, 20), Q(1, 2)
    P, T = z*k+(1-z)*l, z*m+(1-z)*n
    assert 1/(z/m+(1-z)/n) < u < T
    assert shifted_mean(k, l, f, 4*u/3) == Q(652, 79)
    comparison_shift = (8*m*(6*P+7*T)+15*P*T)/(2*(21*P+2*T+40*m))
    old = shifted_mean(m, n, f, comparison_shift)
    assert old == Q(30808649, 83006201) > Q(371, 1000)
    M = shifted_mean(m, n, f, shear_shift(3, k, m))
    assert M == Q(1129, 3109)
    rho = n/(m-n)
    b = k/(k+4*m/3)
    c = 1/(f*(2+b)/5+rho)
    mu = 1/(2*m)
    Cs = (8*k*m*(9*k+8*m)+42*m*k**2*rho)/(3*k+8*m)**2
    margin = 1-(1/k-1/l)*Cs
    assert margin == Q(1039, 6875) > 0
    z_floor = n*(m-u)/(u*(m-n))
    gain = margin*2*mu*c**2*(2-b)**2*f*phi*z_floor/(35*(1+rho))
    cap = 1/(1/M+2*gain)
    assert cap == Q(2230621750, 6143532499) < M < old


def verify_spatial_shear_projection():
    check_projection()
    check_baseline_and_limits()
    check_finite_comparison()
    print("All Fourier eigenvalues, pressure/trace identities and phase-contrast thresholds pass.")
    print("Half (6,1) and incompressible fluid give [12,40/3] by [0,31/86].")
    print("Half (1,1) and (0,infinite shear) give [4/11,1/2] by [53/18,infinity].")
    print("At finite bulk 652/79 the coupled shear ceiling improves the comparison.")


if __name__ == "__main__":
    verify_spatial_shear_projection()
