"""Two-variant laminates testing sharpness of the spatial upper-shear criterion."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left-right) == 0


def green_axial(u, v, k, m):
    """Normal moments E[N3^2] and E[N3^4] in an axisymmetric texture."""
    L = k+4*m/3
    eta = 1/m-1/L
    axial = (1+3*u)/(6*m)-eta*(9*v-6*u+1)/6
    transverse = (1+u)/(4*m)-eta*(u-v)
    tangential = (1-u)/(2*m)-eta*(1-2*u+v)/4
    out = sp.diag(1/(3*L), axial, transverse, transverse, tangential, tangential)
    out[0, 1] = out[1, 0] = (3*u-1)/(sp.sqrt(18)*L)
    return out


def check_perturbation():
    k, l, m, n, x, u = sp.symbols("k l m n x u", positive=True)
    L = k+4*m/3
    t = n-m
    eta = 1/m-1/L
    slope = 1+(x-1/(4*m))/eta
    perturbation = green_axial(Q(1, 3)+u, Q(1, 5)+slope*u, k, m).diff(u)
    d = 3/(8*m)+1/(2*L)
    v0 = 1/(sp.sqrt(2)*L)
    expected = sp.diag(0, d-3*x/2, x, x, -d/2-x/4, -d/2-x/4)
    expected[0, 1] = expected[1, 0] = v0
    assert (expected-perturbation).applyfunc(sp.cancel).is_zero_matrix
    inv_contrast = sp.diag(1/(3*(l-k)), *([1/(2*t)]*5))
    limit = green_axial(Q(1), Q(1), k, m)+inv_contrast
    P = limit[:2, :2]
    equal(P.inv()[1, 1], 2*t*(3*l+4*m)/(3*l+4*n))
    equal(1/limit[2, 2], 2*m*t/n)
    equal(1/limit[4, 4], 2*t)
    direction = sp.Matrix([v0, d-3*x/2])
    objective = (direction.T*P.inv().applyfunc(sp.factor)*direction)[0]
    objective += 4*m*t*x**2/n+4*t*(d/2+x/4)**2
    curvature = sp.factor(sp.diff(objective, x, 2)/2)
    denominator = 48*l*m+57*l*n+136*m*n+4*n**2
    equal(curvature, t*denominator/(4*n*(3*l+4*n)))
    slope_at_zero = sp.factor(sp.diff(objective, x).subs(x, 0))
    constant = sp.factor(objective.subs(x, 0))
    maximum = sp.factor(constant-slope_at_zero**2/(4*curvature))
    criterion = (m-n)*(3*k+8*m)**2-(l-k)*(42*m**2-9*(k+2*m)*(m-n))
    expected_maximum = -9*(9*k*m+6*k*n+8*m**2+12*m*n)*criterion/(
        4*m**2*(3*k+4*m)**2*denominator)
    equal(maximum, expected_maximum)
    equal(maximum.subs(n, 0), constant.subs(n, 0))


def check_certified_pair(n):
    k, m, l = Q(1), Q(1), Q(100)
    g, f = Q(1, 5), Q(1, 2)
    eps, slope = Q(6, 25), Q(3, 5)
    p = 1-g
    center = green_axial(Q(1, 3), Q(1, 5), k, m)
    gram = green_axial(Q(1), Q(1), k, m)
    inv_contrast = sp.diag(1/(3*(l-k)), *([1/(2*(n-m))]*5))
    A0 = inv_contrast+g*center
    pure = sp.diag(3*k, *([2*m]*5))
    variants = []
    for sign in [1, -1]:
        u, v = Q(1, 3)+sign*eps, Q(1, 5)+sign*eps*slope
        assert u**2 < v < u
        green = green_axial(u, v, k, m)
        variants.append(pure+p*(inv_contrast+g*green).inv())
    step = green_axial(Q(1, 3)+eps, Q(1, 5)+eps*slope, k, m)-center
    grain = pure+p*(A0-g**2*step*(A0+p*gram).inv()*step).inv()
    # Directly laminate using the three compatible strain jumps for normal e3.
    axial_jump = sp.Matrix([1/sp.sqrt(3), sp.sqrt(Q(2, 3)), 0, 0, 0, 0])
    W = sp.Matrix.hstack(axial_jump, sp.eye(6)[:, 2], sp.eye(6)[:, 3])
    mean, diff = (variants[0]+variants[1])/2, (variants[0]-variants[1])/2
    actual = mean-diff*W*(W.T*mean*W).inv()*W.T*diff
    assert (grain-actual).applyfunc(sp.cancel).is_zero_matrix
    compliance = grain.inv()
    bulk = 1/(3*compliance[0, 0])
    shear_floor = 5/(2*compliance[1:, 1:].trace())
    s = shear_shift(3, k, m)
    v_core = (1-f)/(1-g)
    assert 1-v_core+v_core*g == f
    K = shifted_mean(bulk, k, v_core, 4*m/3)
    M = shifted_mean(shear_floor, m, v_core, s)
    ceiling = shifted_mean(m, n, f, s)
    maximum_bulk = shifted_mean(k, l, f, 4*m/3)
    assert maximum_bulk == Q(1004, 311)
    # Restore the pure matrix before rotation as in the tangent construction.
    restored = pure+v_core*((grain-pure).inv()+(1-v_core)*center).inv()
    combined = pure+(1-f)*(inv_contrast+f*center-g**2*step*(A0+p*gram).inv()*step).inv()
    assert (restored-combined).applyfunc(sp.cancel).is_zero_matrix
    if n == 0:
        assert bulk == Q(11210146799749, 1216888515124)
        assert K == Q(72549874481492, 22583583058367)
        assert ceiling == Q(17, 52) and M > ceiling+Q(1, 18000)
        H = shifted_mean(k, l, f, 0)
        target, gain = Q(16, 5), Q(1, 18000)
    else:
        assert K == Q(396611593721645296, 123450777894082171)
        assert ceiling == Q(1753, 5218) and M > ceiling+Q(1, 16000)
        H = maximum_bulk
        target, gain = Q(161, 50), Q(1, 40000)
    shift = 4*ceiling/3
    r = (1/(target+shift)-1/(H+shift))/(1/(K+shift)-1/(H+shift))
    assert 0 < r < 1 and shifted_mean(K, H, r, shift) == target
    assert shifted_mean(M, ceiling, r, shear_shift(3, H, ceiling)) > ceiling+gain


def verify_spatial_shear_witness():
    check_perturbation()
    check_certified_pair(Q(0))
    check_certified_pair(Q(1, 100))
    k, m, n, f = Q(1), Q(1), Q(1, 2), Q(1, 2)
    critical = k+(3*k+8*m)**2/(42*m**2/(m-n)-9*(k+2*m))
    assert critical == Q(178, 57)
    assert shifted_mean(k, critical, f, 4*m/3) == Q(2008, 1161)
    assert shifted_mean(m, n, f, shear_shift(3, k, m)) == Q(87, 122)
    print("The optimized two-variant shear gain changes sign exactly at the spatial upper-shear criterion.")
    print("At bulk 16/5, half (1,1) and half (100,0) attain every shear through 17/52 + 1/18000.")
    print("At bulk 161/50, half (1,1) and half (100,1/100) attain a shear above 1753/5218 + 1/40000.")


if __name__ == "__main__":
    verify_spatial_shear_witness()
