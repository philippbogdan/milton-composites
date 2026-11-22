"""Planar bulk-edge laminates and third-order bulk and shear sections."""

import sympy as sp

from verify_bounds import Q


NORMAL = sp.Matrix([[1, 0], [1, 0], [0, 1]])


def branch_fractions(f):
    return (1 + f) / 2, f / (2 - f), 2 * f / (2 + f)


def twice_green(k, m, second, fourth):
    longitudinal, transverse = 1 / (k + m), 1 / m
    mean = (longitudinal + transverse) / 2
    anisotropy = (longitudinal - transverse) / 2
    x, y = sp.re(second), sp.im(second)
    u, v = sp.re(fourth), sp.im(fourth)
    return sp.Matrix([
        [longitudinal, longitudinal * x, longitudinal * y],
        [longitudinal * x, mean + anisotropy * u, anisotropy * v],
        [longitudinal * y, anisotropy * v, mean - anisotropy * u],
    ])


def bulk_edge_grain(matrix, core, f):
    k, m = matrix
    base = sp.diag(k, m, m)
    difference = sp.diag(core[0] - k, core[1] - m, core[1] - m)

    def branch(x, second, fourth):
        green = twice_green(k, m, second, fourth)
        return base + x * difference * (sp.eye(3) + (1 - x) * green * difference).inv()

    upper, lower, weight = branch_fractions(f)
    first = branch(upper, -1, 1)
    second = branch(lower, f / 2, f**2 / 2 - 1)
    traction = (first - second) * NORMAL
    acoustic = NORMAL.T * ((1 - weight) * first + weight * second) * NORMAL
    return (weight * first + (1 - weight) * second
            - weight * (1 - weight) * traction * acoustic.inv() * traction.T)


def verify_finite_edges():
    f = Q(1, 2)
    for matrix, core, diagonal in [
        ((1, 1), (2, 2), (Q(7, 5), Q(294, 215), Q(108, 79))),
        ((2, 2), (1, 1), (Q(10, 7), Q(135, 98), Q(84, 61))),
        ((1, 1), (Q(17, 16), 2), (Q(67, 65), Q(3309, 2420), Q(108, 79))),
        ((Q(17, 16), 2), (1, 1), (Q(100, 97), Q(3075, 2251), Q(1908, 1397))),
    ]:
        grain = bulk_edge_grain(tuple(map(Q, matrix)), tuple(map(Q, core)), f)
        assert grain == sp.diag(*diagonal)
    assert Q(15, 11) < Q(1908, 1397) < Q(3075, 2251) < Q(108, 79) < Q(3309, 2420) < Q(426, 311)
    for k, a, b, old_squared, sign in [
        (Q(7, 5), Q(294, 215), Q(108, 79), Q(410, 100), -1),
        (Q(10, 7), Q(135, 98), Q(84, 61), Q(203, 49), 1),
    ]:
        assert sp.sign((1 + k / a) * (1 + k / b) - old_squared) == sign


def verify_common_bulk():
    f, d = sp.symbols("f d")
    upper, lower, weight = branch_fractions(f)

    def reduced(x, fourth):
        return [1 + x*d / (1 + (1-x)*d*entry)
                for entry in ((1-fourth)/2, (1+fourth)/2)]

    first = reduced(upper, sp.S.One)
    second = reduced(lower, f**2/2 - 1)
    horizontal = weight * first[0] + (1-weight) * second[0]
    vertical = 1 / (weight / first[1] + (1-weight) / second[1])
    square = (1+f*d) * (1+d) / (1+(1-f)*d)
    factors = ((1+(1-f)*d) * (2+(1-f)*(f+2)*d)
               * (2+(f**2-f+2)*d+f**2*(1-f)*d**2))
    assert sp.factor((horizontal*vertical - square)*factors
                     - f**2*(1-f)**2*d**3*(d+1)*(d+2)) == 0
    isotropic = 1 + f*d/(1+(1-f)*d/2)
    assert sp.factor((square-isotropic**2)*(1+(1-f)*d)*(2+(1-f)*d)**2
                     - f*(1-f)**2*d**3*(d+2)) == 0


def verify_geometry():
    f, h = sp.symbols("f h", positive=True)
    phi = 1-f
    upper, lower, weight = branch_fractions(f)
    assert sp.factor(weight*upper + (1-weight)*lower - f) == 0
    for x, second in [(upper, -1), (lower, f/2)]:
        assert sp.factor(x-f + (1-x)*second) == 0
    fourth_high = upper-f + (1-upper)
    fourth_low = lower-f + (1-lower)*(f**2/2-1)
    assert sp.factor(fourth_low + phi*(1+f)) == 0
    a_high = sp.factor(weight*upper/f)
    a_low = sp.factor((1-weight)*lower/f)
    assert sp.factor((a_high*fourth_high**2 + a_low*fourth_low**2)/phi - (1-f**2)) == 0

    # Allow any lower excursion h, keeping the upper local fraction maximal.
    gain = 4*phi**2/f * h*(f-h)/(phi+h)**2
    optimum = f*phi/(2-f)
    assert sp.factor(gain.subs(h, optimum)-f*phi) == 0
    assert sp.factor(sp.diff(gain, h).subs(h, optimum)) == 0

    # The reverse construction uses x_- = f/2 and upper weight f.
    lower = f/2
    assert sp.factor(f*upper+(1-f)*lower-f) == 0
    assert sp.factor(lower-f + (1-lower)*f/(2-f)) == 0
    low_second = lower-f - (1-lower)/sp.sqrt(2-f)
    actual = ((1+f)*phi**2/4 + phi*low_second**2/2)/phi
    z = Q(1, 2)+f*(2*sp.sqrt(2-f)-1-f)/8
    assert sp.simplify(actual-z) == 0
    assert sp.expand(4*(2-f)-(1+f)**2-phi*(7+f)) == 0
    half = (13+2*sp.sqrt(6))/32
    assert sp.simplify(z.subs(f, Q(1, 2))-half) == 0
    assert 6/(2+half)-1 < Q(27, 20) < Q(11, 8) < 2/(2-half)
    assert 32*(4-half)/195 < Q(13, 23) < Q(7, 12) < 32*(3+half)/195


def verify_cubic_tensors():
    # Compare the two projected cubic coefficients with direct layer perturbations.
    f, k, m = Q(1, 2), Q(1), Q(1)
    h, s = Q(1, 8), Q(1)
    base, contrast = sp.diag(k, m, m), sp.diag(h, s, s)
    upper, lower, weight = branch_fractions(f)
    coarse = NORMAL * (NORMAL.T * base * NORMAL).inv() * NORMAL.T

    def series(x, second, fourth):
        green = twice_green(k, m, second, fourth)
        first = x * contrast
        two = -(1-x) * first * green * contrast
        three = -(1-x) * two * green * contrast
        return [first, two, three]

    a = 1/(2*(k+m))
    b = (a+1/(2*m))/2
    c = a-b
    for x_low, w, high_moments, low_moments, z1, z2 in [
        (lower, weight, (-1, 1), (f/2, f**2/2-1), 0, 1-f**2),
        (f/2, f, (sp.I, -1), (-1/sp.sqrt(2-f), f/(2-f)), (13+2*sp.sqrt(6))/32, 0),
    ]:
        top = series(upper, *high_moments)
        bottom = series(x_low, *low_moments)
        one, two = top[0]-bottom[0], top[1]-bottom[1]
        mean_first = (1-w)*top[0]+w*bottom[0]
        second = w*top[1]+(1-w)*bottom[1]-w*(1-w)*one*coarse*one
        third = (w*top[2]+(1-w)*bottom[2]-w*(1-w)
                 * (one*coarse*two+two*coarse*one-one*coarse*mean_first*coarse*one))
        var = f*(1-f)
        assert sp.simplify(second[0, 0]+2*h**2*a*var) == 0
        assert sp.simplify((second[1, 1]+second[2, 2])/2+2*s**2*b*var) == 0
        assert sp.simplify(third[0, 0]-4*h**2*var*a**2*(h*(1-f)+s*z1)) == 0
        shear = 4*s**2*var*(h*a**2*z1/2+s*b**2*(1-f)+s*c**2*z2)
        assert sp.simplify((third[1, 1]+third[2, 2])/2 - shear) == 0

    # At the bulk midpoint of half (1+epsilon,1+epsilon), half (1,1).
    floor = a**2/4 + b**2/2
    assert (floor, floor+c**2) == (Q(11, 128), Q(13, 128))


def verify_reuss_bulk_limits():
    d = sp.symbols("d")
    for f in (Q(1, 5), Q(1, 2), Q(4, 5)):
        phi = 1-f
        upper_mass, lower_mass = f*(1+f)/2, f*phi/2
        low_mode = sp.sqrt((2-f)/(2*f*phi))
        high = sp.Matrix([sp.sqrt(phi/f), sp.sqrt(phi/(f*(1+f))), 0, 0])
        low = sp.Matrix([-sp.sqrt(f/phi), 0, low_mode, low_mode])
        directions = sp.Matrix([[1, 0], [0, 1],
                                [-1/sp.sqrt(2-f), sp.sqrt(phi/(2-f))],
                                [-1/sp.sqrt(2-f), -sp.sqrt(phi/(2-f))]])
        indicator = upper_mass*high + lower_mass*low
        gram = (upper_mass*high*high.T + lower_mass*low*low.T)
        matrix = gram.multiply_elementwise(directions*directions.T)
        identity = sp.eye(4)
        assert (matrix-phi*identity/2)*(matrix-(1+f)*identity/2) == sp.zeros(4)
        z = Q(1, 2)+f*(2*sp.sqrt(2-f)-1-f)/8
        assert sp.simplify((indicator.T*matrix*indicator)[0]/(f*phi)-z) == 0
        reuss = (indicator.T*(identity+d*matrix).inv()*indicator)[0]/(f*phi)
        denominator = (1+d/2)**2-(f*d/2)**2
        assert sp.factor(reuss*denominator-(1+d*(1-z))) == 0
        assert sp.factor(reuss.subs(d, -d/(1+d))*denominator-(1+d)*(1+d*z)) == 0

    for original, transformed in [
        (Q(67, 65), Q(134, 197)), (Q(100, 97), Q(100, 147)),
    ]:
        assert original/(1+original/2) == transformed
    for original, transformed in [
        (Q(3075, 2251), Q(6150, 1427)), (Q(108, 79), Q(108, 25)),
    ]:
        assert original/(1-original/2) == transformed
    k = sp.symbols("k", positive=True)
    for m, z, bulk_shift, value, slope in [
        (Q(1), Q(1, 4), Q(8, 7), Q(15, 11), Q(1, 242)),
        (Q(2), Q(3, 4), Q(8, 5), Q(26, 19), Q(6, 361)),
    ]:
        shift = k*m/(k+2*m)
        shear = 2/(1/(2+shift)+1/(1+shift))-shift
        assert 1/(z/2+(1-z)) == bulk_shift
        assert shear.subs(k, 1) == value
        assert z*sp.diff(shear, k).subs(k, 1) == slope


def verify_laminate_determinant():
    x, u1, u2, v1, v2, jump = sp.symbols("x u1 u2 v1 v2 jump", real=True)
    u, v = u1+sp.I*u2, v1+sp.I*v2
    matrix = sp.Matrix([[x, sp.conjugate(u), sp.conjugate(v)],
                        [u, x, sp.conjugate(u)], [v, u, x]])
    expected = x**3-x*(2*abs(u)**2+abs(v)**2)+2*sp.re(u**2*sp.conjugate(v))
    assert sp.expand(matrix.det()-expected) == 0
    normal = (3+4*sp.I)/5
    wave = sp.Matrix([1, normal, normal**2])
    assert sp.Poly((matrix+jump*wave*wave.H).det(), jump).degree() == 1


def verify_planar_branch_laminates():
    verify_finite_edges()
    verify_common_bulk()
    verify_geometry()
    verify_cubic_tensors()
    verify_reuss_bulk_limits()
    verify_laminate_determinant()
    print("Planar branch laminates give the full finite bulk section and sharp cubic shear sections.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_branch_laminates()
