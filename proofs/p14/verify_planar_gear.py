"""Symbolic checks for the planar solid–void stress construction."""

import sympy as sp


J = sp.Matrix([[0, -1], [1, 0]])


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def area_derivative(points, velocities):
    doubled = 0
    for i, point in enumerate(points):
        j = (i+1) % len(points)
        doubled += cross(velocities[i], points[j]) + cross(point, velocities[j])
    return sp.expand(doubled/2)


def stream_increment(points, residuals):
    # Each velocity is affine along its bar, so trapezoidal integration is exact.
    return sp.expand(sum(
        (-J*(left+right)).dot(end-start)/2
        for start, end, left, right in zip(points, points[1:], residuals, residuals[1:])
    ))


def check_trapezoid():
    length, height, first, second = sp.symbols("L H first second")
    origin, top = sp.zeros(2, 1), sp.Matrix([length, 0])
    left = sp.Matrix([-length/2, height])
    right = left+2*top
    shift = sp.Matrix(sp.symbols("u v"))
    points = [origin, top, right, left]
    values = [shift, shift+first*J*top, shift+second*J*left, shift+second*J*left]
    constraint = sp.expand((right-top).dot(values[2]-values[1]))
    assert sp.expand(constraint+length*height*(first+second)) == 0
    change = area_derivative(points, values)
    assert sp.simplify(change.subs(second, -first)) == 0
    integral = stream_increment(points+[origin], values+[shift])
    assert sp.expand(integral+change) == 0


def check_stage_and_airypaths():
    f11, f12, f22 = sp.symbols("a b c")
    stress = sp.Matrix([[f11, f12], [f12, f22]])
    gradient = stress*J
    assert gradient.trace() == 0
    assert gradient-gradient.T == stress.trace()*J
    background = -J*gradient
    assert background == background.T and J*background*J.T == stress
    step, px, py = sp.symbols("h x y", real=True)
    center = sp.Matrix([px, py])
    spins = []
    for i in range(2):
        n = sp.eye(2)[:, i]
        direction = (n+J*n)/sp.sqrt(2)
        across = J*direction
        delta = step*n
        end = center+delta
        spin = sp.expand((n+J*n).dot(gradient*n))
        spins.append(spin)
        points, values = [], []
        for sign in (-1, 1):
            offset = 2*sign*step
            start_pin = center+(offset+delta.dot(across)/2)*across
            end_pin = end+(offset-delta.dot(across)/2)*across
            assert (end_pin-start_pin-direction*delta.dot(direction)).applyfunc(sp.expand).is_zero_matrix
            start_value = gradient*center+spin*J*(start_pin-center)
            end_value = gradient*end+spin*J*(end_pin-end)
            assert sp.expand((end_pin-start_pin).dot(end_value-start_value)) == 0
            points.extend([start_pin, end_pin])
            values.extend([start_value, end_value])
            route = [center, start_pin, end_pin, end]
            residuals = [sp.zeros(2, 1), start_value-gradient*start_pin,
                         end_value-gradient*end_pin, sp.zeros(2, 1)]
            assert stream_increment(route, residuals) == 0
        order = [0, 1, 3, 2]
        assert area_derivative([points[j] for j in order], [values[j] for j in order]) == 0
    assert sp.expand(sum(spins)-stress.trace()) == 0


def check_full_network():
    """Eliminate bar, ground and hinge velocities before projecting onto mean stress."""
    a, b, c = sp.symbols("a b c")
    gradient = sp.Matrix([[a, b], [b, c]])*J
    arms = sp.symbols("w0:4")
    internal = list(arms)
    equations = []
    # Rotate the same rational isosceles trapezoid through the three sectors.
    # The initial angle is immaterial to the constraint.
    rotation = sp.Matrix([[-7, -24], [24, -7]])/25
    axes = sp.eye(2)
    for i in range(3):
        top = axes[:, 0]
        left = axes*sp.Matrix([-sp.Rational(1, 2), sp.Rational(12, 7)])
        right = left+2*top
        slider = sp.Matrix(sp.symbols(f"s{i}x s{i}y"))
        side_spin = sp.Symbol(f"k{i}")
        internal.extend([*slider, side_spin])
        equations.extend(slider-arms[i+1]*J*left)
        equations.extend(slider-arms[i]*J*top-side_spin*J*(right-top))
        axes = axes*rotation

    # Two edges and three stages per edge. Use the cardinal hub pivots as
    # references on the two end bars and a separate spin at every interior bar.
    for i in range(2):
        n = sp.eye(2)[:, i]
        v = n+J*n
        w = J*v
        centers = [n*sp.Rational(j, 5) for j in (1, 2, 3, 4)]
        motion = [(sp.zeros(2, 1), sp.zeros(2, 1), arms[i])]
        for j in (1, 2):
            ux, uy, spin = sp.symbols(f"u{i}{j} v{i}{j} w{i}{j}")
            internal.extend([ux, uy, spin])
            motion.append((centers[j], sp.Matrix([ux, uy]), spin))
        motion.append((n, gradient*n, arms[i+2]))
        for j in range(3):
            center, end = centers[j:j+2]
            shift = (end-center).dot(w)/w.dot(w)
            (p0, u0, s0), (p1, u1, s1) = motion[j:j+2]
            for sign in (-1, 1):
                start_pin = center+(sign+shift/2)*w
                end_pin = end+(sign-shift/2)*w
                u_start = u0+s0*J*(start_pin-p0)
                u_end = u1+s1*J*(end_pin-p1)
                equations.append((end_pin-start_pin).dot(u_end-u_start))
    matrix = sp.linear_eq_to_matrix(equations, [a, b, c, *internal])[0]
    projected = sp.Matrix.hstack(*matrix.nullspace())[:3, :]
    assert projected.rank() == 2 and (sp.Matrix([[1, 0, 1]])*projected).is_zero_matrix


def check_constituent_limit():
    a, b, c, k, m, f = sp.symbols("a b c k m f", positive=True)
    det = a*c-b**2
    dev_squared = (a-c)**2/2+2*b**2
    finite = (a+c)**2/(4*k)+dev_squared/(2*m)
    assert sp.expand(finite-(1+m/k)*dev_squared/(2*m)-det/k) == 0
    bulk = f*k*m/(m+(1-f)*k)
    shear = f*k*m/((2-f)*k+2*(1-f)*m)
    assert sp.factor((1+m/k)/(1/bulk-1/k)-f*m/(1-f)) == 0
    assert sp.factor((1+m/k)/(1/shear+1/k)-f*m/(2-f)) == 0
    example = {k: 1, m: 1, f: sp.Rational(3, 4)}
    assert (bulk.subs(example), shear.subs(example)) == (sp.Rational(3, 5), sp.Rational(3, 7))


def check_honeycomb_and_scaling():
    # Check both independent shear modes of the finite pressure material.
    normals = sp.Matrix([[1, 0], [-sp.Rational(1, 2), sp.sqrt(3)/2],
                         [-sp.Rational(1, 2), -sp.sqrt(3)/2]])
    assert sp.ones(1, 3)*normals == sp.zeros(1, 2)
    assert normals.T*normals == sp.Rational(3, 2)*sp.eye(2)
    for strain in (sp.diag(1, -1), sp.Matrix([[0, 1], [1, 0]])):
        axial = sp.Matrix([row.dot(strain*row) for row in (normals[i, :].T for i in range(3))])
        p = -sp.Rational(2, 3)*normals.T*axial
        assert normals*p+axial == sp.zeros(3, 1)
    delta = sp.Symbol("delta", positive=True)
    h, width = delta**sp.Rational(1, 10), delta**sp.Rational(1, 5)
    pin = delta**(-sp.Rational(2, 5))
    beta = sp.sqrt(delta)/width**sp.Rational(3, 2)+1/sp.sqrt(pin)
    assert pin*width**2 == 1 and sp.simplify(beta**2/h**3-4*h) == 0


def verify_planar_gear():
    check_trapezoid()
    check_stage_and_airypaths()
    check_full_network()
    check_constituent_limit()
    check_honeycomb_and_scaling()
    print("The planar pressure linkages admit precisely the traceless mean stresses.")
    print("Trapezoid and rectangle area variations, both Airy paths, and incompressible limits check exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_gear()
