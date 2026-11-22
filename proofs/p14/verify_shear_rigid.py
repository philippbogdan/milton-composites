"""Exact checks for conformal hinges, shear-rigid substitution and large shear."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import matrix_pair, shear_shift


def same(first, second):
    assert sp.cancel(first - second) == 0


def verify_hinges():
    position = sp.Matrix(sp.symbols("x1:4"))
    a, omega, c = [sp.Matrix(sp.symbols(prefix + "1:4")) for prefix in ("a", "w", "c")]
    dilation, line_parameter = sp.symbols("d s")
    motion = a + omega.cross(position) + dilation*position + 2*c.dot(position)*position - position.dot(position)*c
    gradient = motion.jacobian(position)
    assert ((gradient+gradient.T)/2 -
            (dilation+2*c.dot(position))*sp.eye(3)).applyfunc(sp.expand) == sp.zeros(3)
    point, direction = sp.Matrix([2, 1, -1]), sp.Matrix([1, 2, 2])/3
    line = motion.subs(dict(zip(position, point+line_parameter*direction)))
    variables = list(a) + list(omega) + [dilation] + list(c)
    # The three coefficients in each component are the conditions for matching
    # on the entire edge. The only relative motion left is rotation about it.
    coeffs = sp.Matrix([sp.expand(v).coeff(line_parameter, p) for v in line for p in range(3)])
    matrix = coeffs.jacobian(variables)
    assert matrix.rank() == 9
    rotation = point.cross(direction).col_join(direction).col_join(sp.zeros(4, 1))
    assert matrix*rotation == sp.zeros(9, 1)
    axes = list(sp.eye(3).columnspace())
    columns = []
    for i, point in enumerate([sp.Matrix([0, 0, 0]), sp.Matrix([3, 1, 2]), sp.Matrix([2, 4, 3])]):
        axis = axes[i]
        for center in [point, point+axes[(i+1)%3]]:
            columns.append(center.cross(axis).col_join(axis))
    hinge_basis = sp.Matrix.hstack(*columns)
    assert abs(hinge_basis.det()) == 1
    endpoint = sp.Matrix(sp.symbols("v1:7"))
    assert hinge_basis*hinge_basis.inv()*endpoint == endpoint


def verify_substitution():
    k, l, m, f, x = sp.symbols("k l m f x", positive=True)
    phi = 1-f
    b = 4*m/3
    mean = f*k+phi*l
    wet = x+(1-k*x)**2/(mean-k**2*x)
    same(wet.subs(x, 0), 1/mean)
    same(wet.subs(x, f/(k+phi*b)), 1/shifted_mean(k, l, f, b))
    same(sp.diff(wet, x), (mean-k)**2/(mean-k**2*x)**2)
    # An anisotropic compliance in an orthonormal strain basis; the first
    # three coordinates are the diagonal entries. Test the stress supremum.
    identity = sp.Matrix([1, 1, 1, 0, 0, 0])
    rigid = (sp.diag(3, 7, 2, 2, 2, 1) + sp.ones(6))/50
    B = 3*identity
    a = 9*Q(3, 2)
    w = identity-rigid*B
    g = a-B.dot(rigid*B)
    assert g > 0
    transformed = rigid+w*w.T/g
    stress = sp.Matrix(sp.symbols("s1:7"))
    q = sp.Symbol("q")
    residual = stress-q*B
    objective = 2*q*identity.dot(stress)-a*q**2+residual.dot(rigid*residual)
    optimum = w.dot(stress)/g
    same(sp.diff(objective, q).subs(q, optimum), 0)
    same(objective.subs(q, optimum), stress.dot(transformed*stress))
    for fluid_bulk, left, right in [(Q(2), Q(24, 17), Q(3, 2)), (Q(1, 2), Q(18, 25), Q(3, 4))]:
        data = {k: 1, l: fluid_bulk, m: 1, f: Q(1, 2)}
        assert shifted_mean(k, l, f, b).subs(data) == left
        assert mean.subs(data) == right
        assert ((m+phi*shear_shift(3, k, m))/f).subs(data) == Q(53, 18)


def verify_shear_comparison():
    e, h, z, P = sp.symbols("e h z P", positive=True)
    p, q = P+z*h, (1-z)*e
    numerator = 8*(6*q+7*p)+15*e
    denominator = 2*((21*q+2*p)*e+40*q*p)
    difference = numerator*denominator.subs(z, 0)-denominator*numerator.subs(z, 0)
    same(difference, 70*e*z*((3*e+8*P)**2-42*e*h+8*h*(9*e+8*P)*z))
    same((numerator/denominator).subs(z, 0), shear_shift(3, 1/P, 1/e))
    k, m, l = sp.symbols("k m l", positive=True)
    same(((3*e+8*P)**2/(42*e)).subs({e: 1/m, P: 1/k}), (3*k+8*m)**2/(42*k**2*m))
    complementary = (numerator-3*denominator/(2*e)).subs({P: 0, h: 1/l, e: 1/m})
    same(complementary, z*(15-70*m/l+120*m*z/l)/m)
    same(sp.solve(15-70*m/l, l)[0], 14*m/3)
    assert (5+Q(1, 2)*Q(4, 3))/Q(1, 2) == Q(34, 3)
    assert (1+Q(1, 2)*Q(3, 2))/Q(1, 2) == Q(7, 2)


def verify_large_shear_sections():
    t, r = sp.symbols("t r", positive=True)
    f, k, m, l = Q(1, 2), Q(1), Q(1), Q(2)
    low, high = (k, m), (l, t)
    g = f+(1-f)*r
    inner = matrix_pair(3, low, high, 1-g)
    bulk, shear = [sp.cancel(x) for x in matrix_pair(3, high, inner, f/g)]
    for value, lo, hi, left_shift, right_shift in [
        (bulk, k, l, 4*m/3, 4*t/3), (shear, m, t, shear_shift(3, k, m), shear_shift(3, l, t)),
    ]:
        shift = 1/((1-r)/(hi+left_shift)+r/(hi+right_shift))-hi
        same(value, shifted_mean(lo, hi, f, shift))
    minimum = shifted_mean(k, l, f, 4*m/3)
    constant = 10*(4*m/3)*f**2*(k-l)**2/(7*((1-f)*k+f*l+4*m/3)**2)
    assert constant == Q(120, 2023)
    # Along r=t^(-1/2), form the product directly as a rational function.
    product = sp.cancel((t*(bulk-minimum)/shear).subs(t, 1/r**2))
    limit = product.subs(r, 0)
    assert limit.is_finite and limit >= constant
    assert limit == Q(75, 289)


def verify_shear_rigid():
    verify_hinges()
    verify_substitution()
    verify_shear_comparison()
    verify_large_shear_sections()
    print("An edge leaves one rigid rotation and the six hinges span all relative rigid motions.")
    print("The shear-rigid rectangles and the complementary threshold l >= 14m/3 pass.")
    print("The large-shear laminate and coupled corner estimate pass at every bulk parameter.")


if __name__ == "__main__":
    verify_shear_rigid()
