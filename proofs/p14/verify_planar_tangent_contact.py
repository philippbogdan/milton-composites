"""Check the rotating planar normals and the resulting bulk and shear changes."""

import sympy as sp

from verify_bounds import Q
from verify_planar_matrix_tangents import coefficient


def compact(matrix):
    return matrix.applyfunc(sp.cancel)


def planar_curve(k, m, l, n, f, z, tilt_mass=None):
    """Exact bulk K and (1/K+1/M)^2 of the isotropic material, z=sin(angle)^2."""
    k, m, l, n, f, z = map(sp.sympify, (k, m, l, n, f, z))
    rho = f/4 if tilt_mass is None else sp.sympify(tilt_mass)
    g = (1+rho)/2
    d = (f-2*rho+2*rho*z)/4
    e = (f-2*rho*z)/4
    a, w = 1/(k+m), 1/m
    eta = w-a
    material = sp.diag(k, m, m)
    inverse_contrast = sp.diag(1/(l-k), 1/(n-m), 1/(n-m))

    def angular(mass, horizontal, vertical_square):
        moments = sp.diag(a*mass, w*mass-eta*(mass-vertical_square),
                          w*mass-eta*vertical_square)
        moments[0, 1] = moments[1, 0] = a*horizontal
        return moments

    # The two variants have an unnormalized half-difference in their vertical first moment.
    p = (inverse_contrast+angular(1, 0, rho*z)).inv()
    correction = (a*rho)**2*z*sp.diag(p[2, 2], 0, p[0, 0])
    leaf = material+(1-g)*compact((inverse_contrast+angular(g, -(1-g), rho*z)-correction).inv())
    sibling = material+(1-rho)*compact((inverse_contrast+angular(rho, 0, rho*z)).inv())
    weight = d/(1-g)
    compatible = sp.Matrix([[1, 0], [-1, 0], [0, 1]])
    jump = compact((leaf-sibling)*compatible)
    middle = compact(compatible.T*((1-weight)*leaf+weight*sibling)*compatible)
    parent = compact(weight*leaf+(1-weight)*sibling-weight*(1-weight)*jump*middle.inv()*jump.T)
    mass = d+rho
    extra = angular(d+2*e, d, 2*e)/(1-mass)
    difference = compact(parent-material)
    root = compact(material+(1-f)/(1-mass)*difference*compact((sp.eye(3)+extra*difference).inv()))

    # Equal laminate with the quarter-turn rotation, followed by isotropic rotations.
    bulk, coupling, shear1, shear2 = root[0, 0], root[0, 1], root[1, 1], root[2, 2]
    assert root[0, 2] == root[1, 2] == 0
    bulk_rotated = sp.factor(bulk-coupling**2/shear1)
    first_rotated = sp.factor(shear1-coupling**2/(bulk+shear2))
    shifted_compliance = sp.factor((1/bulk_rotated+1/first_rotated)*(1/bulk_rotated+1/shear2))
    return bulk_rotated, shifted_compliance


def check_rotations():
    y, a, w, h, t = sp.symbols("y a w h t", nonzero=True, real=True)
    ctheta = sp.sqrt(1-y**2)
    rho = sp.Symbol("rho", positive=True)
    g, eta = (1+rho)/2, w-a

    def green(q):
        z = sp.Matrix(q)
        return sp.Matrix([[a]]).row_join(a*z.T).col_join(
            (a*z).row_join(w*sp.eye(2)-eta*z*z.T))

    def normal_average(sign):
        return ((1-g)*green((-1, 0))
                +rho*(green((ctheta, sign*y))+green((-ctheta, sign*y)))/2)

    plus, minus = normal_average(1), normal_average(-1)
    average, difference = (plus+minus)/2, ((plus-minus)/2).applyfunc(sp.simplify)
    effective = (average+(1-g)*green((1, 0))).applyfunc(sp.simplify)
    expected_green = sp.diag(a, w-eta*(1-rho*y**2), w-eta*rho*y**2)
    assert (effective-expected_green).applyfunc(sp.factor).is_zero_matrix
    direction = sp.zeros(3)
    direction[0, 2] = direction[2, 0] = 1
    assert difference == a*rho*y*direction

    inverse = (sp.diag(1/h, 1/t, 1/t)+effective).inv()
    response = direction*inverse*direction
    ratio = (response[1, 1]+response[2, 2])/response[0, 0]
    assert sp.factor(ratio-(1/h+a)**(-1)*(1/t+w-eta*rho*y**2)) == 0
    k, m, l, n = sp.symbols("k m l n", positive=True)
    vertex = ratio.subs(y, 0).subs({a: 1/(k+m), w: 1/m, h: l-k, t: n-m})
    assert sp.factor(vertex-(l-k)*(k+m)*n/((l+m)*m*(n-m))) == 0
    for data, expected in (((2, 2, 1, 1), Q(196, 507)), ((2, 1, 1, 2), -Q(75, 128))):
        k, m, l, n = map(Q, data)
        bulk = 1/(Q(1, 2)/(k+m)+Q(1, 2)/(l+m))-m
        shift = k*m/(k+2*m)
        shear = 1/(Q(1, 2)/(m+shift)+Q(1, 2)/(n+shift))-shift
        assert coefficient(k, m, l, n)*(shear-m)**2/(2*(bulk-k)**2) == expected
    print("Planar normal moments, exact leaf ratio, both signs of the physical slope.")


def nonnegative_on_unit_interval(expr, variable):
    # Multiplication by (1+t)^degree clears z=t/(1+t) with a positive factor.
    t = sp.Symbol("t", nonnegative=True)
    signs = []
    for polynomial in sp.fraction(sp.factor(expr)):
        p = sp.Poly(polynomial, variable)
        lifted = sum(value*t**i*(1+t)**(p.degree()-i) for (i,), value in p.terms())
        coeffs = sp.Poly(lifted, t).coeffs()
        signs.append(set(sp.sign(c) for c in coeffs))
    assert signs[0] == signs[1] and len(signs[0]) == 1 and 0 not in signs[0]


def single_normal_curve(k, m, l, n, f, g, weight, plus, minus):
    """Return bulk and squared shifted compliance of two reflected normal laws."""
    k, m, l, n, f, weight = map(sp.sympify, (k, m, l, n, f, weight))
    a, w = 1/(k+m), 1/m
    eta, c = w-a, 1/(n-m)+w
    h = 1/(1/(l-k)+a)
    x = h*a*c/(2*c-eta-a*a*h)
    def green(law):
        u, v = law
        assert u*u <= v <= 1
        return sp.Matrix([[a, a*u, 0], [a*u, w-eta*v, 0], [0, 0, w-eta*(1-v)]])
    iso = sp.diag(a, w-eta/2, w-eta/2)
    wave = sp.Matrix([[a, a, 0], [a, a, 0], [0, 0, w]])
    gp, gm = green(plus), green(minus)
    direction = gp-gm
    assert direction[1, 1] == x*direction[0, 1]
    inverse_contrast = sp.diag(1/(l-k), 1/(n-m), 1/(n-m))
    middle = compact((inverse_contrast+g*((1-weight)*gp+weight*gm)+(1-g)*wave).inv())
    root = sp.diag(k, m, m)+(1-f)*compact((
        inverse_contrast+f*iso-g**2*weight*(1-weight)*direction*middle*direction).inv())
    bulk, mix, first, second = root[0, 0], root[0, 1], root[1, 1], root[2, 2]
    bulk = sp.factor(bulk-mix**2/first)
    first = sp.factor(first-mix**2/(root[0, 0]+second))
    compliance = sp.factor((1/bulk+1/first)*(1/bulk+1/second))
    return bulk, compliance


def check_finite_arcs():
    z = sp.Symbol("z", nonnegative=True)
    f = Q(1, 2)
    for data, last, second, first_bulk, sample_bulk, sample_bracket in (
        ((2, 2, 1, 1), Q(2046634, 1432845), Q(55626725749, 230851296), -Q(1, 10192),
         Q(16971230, 11880479), (Q("1.38458576"), Q("1.38458664"))),
        ((2, 1, 1, 2), Q(1529550, 1092451), -Q(1771459375, 3542528), Q(1, 20800),
         Q(37990390, 27135251), (Q("1.37497758"), Q("1.37497805"))),
    ):
        k, m, l, n = map(Q, data)
        bulk, compliance = planar_curve(k, m, l, n, f, z)
        kstar = bulk.subs(z, 0)
        mstar = 1/(sp.sqrt(compliance.subs(z, 0))-1/kstar)
        a = 1/(k+m)
        tk = sp.factor((1-f)*(1/(kstar-k)-1/(bulk-k)))
        tm = coefficient(k, m, l, n)*tk/(2*(1+(1/m-a)*tk/(a**2*f)))
        comparison = sp.factor(m+1/(1/(mstar-m)-tm/(1-f)))
        assert bulk.subs(z, 1) == last and bulk.diff(z).subs(z, 0) == first_bulk
        square_gap = sp.factor(compliance-(1/bulk+1/comparison)**2)
        assert square_gap.subs(z, 0) == square_gap.diff(z).subs(z, 0) == 0
        conversion = 2*(1/kstar+1/mstar)/mstar**2
        assert square_gap.diff(z, 2).subs(z, 0)/(2*conversion*first_bulk**2) == second
        guide = sp.factor(comparison-second*(bulk-kstar)**2)
        nonnegative_on_unit_interval(guide, z)
        nonnegative_on_unit_interval(sp.sign(second)*((1/bulk+1/guide)**2-compliance), z)
        nonnegative_on_unit_interval(sp.sign(first_bulk)*bulk.diff(z), z)
        assert bulk.subs(z, f) == sample_bulk
        sample_shift = compliance.subs(z, f)
        lo, hi = sample_bracket
        assert (1/sample_bulk+1/hi)**2 < sample_shift < (1/sample_bulk+1/lo)**2
        assert lo < comparison.subs(z, f) < hi
    print("Two finite physical bulk intervals and uniform quadratic gaps to the planar curves.")


def check_single_normal_arcs():
    from verify_planar_matrix_tangents import shifted

    z = sp.Symbol("z", nonnegative=True)
    f = Q(1, 2)
    centered = (f, f, (Q(3, 5), Q(19, 50)), (-Q(3, 5), Q(31, 50)))
    tilted = (Q(6, 25), Q(11, 31), (Q(4, 5), Q(16, 25)), (-1, 1))
    angle_factor = 10*sp.sqrt(Q(11, 5))/9
    for data, laws, bound, last, third_coefficient, sample_bracket in (
        ((1, 1, 2, 2), centered, Q(918, 1000), Q(817897, 582299), 175*sp.sqrt(6)/484,
         (Q("1.36411109"), Q("1.36415010"))),
        ((1, 2, 2, 1), centered, Q(815, 1000), Q(1288652, 905615), 2401*sp.sqrt(6)/7220,
         (Q("1.36913680"), Q("1.36917436"))),
        ((1, 1, 2, 2), tilted, Q(39, 100), Q(47688194071571, 34004243265121),
         35*sp.sqrt(6)*angle_factor/363, (Q("1.36387584"), Q("1.36388171"))),
        ((1, 2, 2, 1), tilted, Q(359, 1000), Q(3367187441627302, 2361064802885377),
         2401*sp.sqrt(6)*angle_factor/27075, (Q("1.36875616"), Q("1.36876128"))),
    ):
        k, m, l, n = map(Q, data)
        largest, weight, plus, minus = laws
        # The compensating moment at the far end is feasible. Smaller g adds positive angular mass.
        u = -largest*(weight*plus[0]+(1-weight)*minus[0])
        v = f/2-largest*(weight*plus[1]+(1-weight)*minus[1])
        assert u*u <= (f-largest)*v and 0 <= v <= f-largest
        bulk, compliance = single_normal_curve(k, m, l, n, f, largest*z, weight, plus, minus)
        kstar = bulk.subs(z, 0)
        mstar = shifted(m, n, f, k*m/(k+2*m))
        ratio = coefficient(k, m, l, n)
        a, c = 1/(k+m), 1/(n-m)+1/m
        gamma = 1/(1/(l-k)+a)-ratio/(2*c-1/m+a)
        tau = sp.factor(1/(kstar-k)-1/(bulk-k))
        curve = sp.factor(m+1/(1/(mstar-m)-ratio*tau/(2*(1-gamma*tau))))
        explicit = ((35*bulk-94)/(35*bulk-82) if n > m
                    else 2*(23*bulk-70)/(11*bulk-70))
        assert sp.factor(curve-explicit) == 0
        sign = sp.sign(n-m)
        distance = sp.factor(sign*(bulk-kstar))
        assert bulk.subs(z, 1) == last
        nonnegative_on_unit_interval(sign*bulk.diff(z), z)
        # Show sign*(C+sign*A*d^(3/2)-M)>=0 after clearing the square root.
        b = sp.factor(bulk**2*compliance-1)
        p = sp.factor(sign*(b*curve**2-2*bulk*curve-bulk**2+b*bound**2*distance**3))
        q = sp.factor(2*bound*(b*curve-bulk))
        for test in (q, sp.factor(q*q*distance**3-p*p), curve-1, Q(1, 100)-distance):
            nonnegative_on_unit_interval(test, z)
        difference = sp.factor(compliance-(1/bulk+1/curve)**2)
        leading_m = sp.factor(difference/z**3).subs(z, 0)/(2*(1/kstar+1/mstar)/mstar**2)
        leading_k = sp.factor(distance/z**2).subs(z, 0)
        assert sp.simplify(abs(leading_m)/leading_k**Q(3, 2)-third_coefficient) == 0
        sample = bulk.subs(z, f)
        lo, hi = sample_bracket
        assert (1/sample+1/hi)**2 < compliance.subs(z, f) < (1/sample+1/lo)**2
        assert lo < curve.subs(z, f) < hi
    print("Uniform 3/2-power constants on four finite arcs and four interior shear brackets.")


def check_optimized_third_order():
    h, a, c, eta = sp.symbols("H a c eta", nonzero=True)
    z, t = sp.symbols("z t", real=True)
    x = h*a*c/(2*c-eta-h*a*a)
    direction = sp.Matrix([[0, 1, 0], [1, x, 0], [0, 0, -x]])
    reference = sp.Matrix([[1/h, a, 0], [a, c-eta, 0], [0, 0, c]]).inv()
    j = direction*reference*direction
    ratio = sp.factor((j[1, 1]+j[2, 2])/j[0, 0])
    increment = sp.Matrix([[0, -a*z, 0], [-a*z, eta*t, 0], [0, 0, -eta*t]])
    cubic = -direction*reference*increment*reference*direction
    loss = cubic[1, 1]+cubic[2, 2]-ratio*cubic[0, 0]
    ell = 2*h**2*a**2*c*(2*c-eta)/((2*c-eta-h*a*a)**2*(c-eta-h*a*a))
    lam = a*x/eta
    assert sp.factor(loss-ell*(z+t/(2*lam))) == 0
    for data, expected in (((1, 1, 2, 2), 14*sp.sqrt(11)/121),
                           ((1, 2, 2, 1), 4802*sp.sqrt(11)/45125)):
        k, m, l, n = map(Q, data)
        f = Q(1, 2)
        av = 1/(k+m)
        et = 1/m-av
        sub = {a: av, eta: et, c: 1/(n-m)+1/m, h: 1/(1/(l-k)+av)}
        bulk = (1/(l-k)+f*av)**-1
        shear = (1/(n-m)+f*(1/m-et/2))**-1
        unit = abs((1-f)*shear**2*av**2*ell.subs(sub)/2)
        unit /= abs((1-f)*bulk**2*av**2*j[0, 0].subs(sub))**Q(3, 2)
        angular_ratio = sp.factor(lam.subs(sub))
        assert angular_ratio == Q(1, 5)
        assert sp.simplify(unit*sp.sqrt((1+angular_ratio)*(2+angular_ratio))-expected) == 0
    # Two extremal laws in the positive moment cone approach the sharp class coefficient.
    lam, h = sp.symbols("lambda h", positive=True)
    up, vp, vm = 1-h, (1-h)**2, sp.S.One
    difference = (vm-vp)/lam
    um = up-difference
    def angular_cost(u, v):
        return 1-u+(1-v)/(2*lam)
    for evaluated, expected in ((angular_cost(up, vp), (1+lam)/2),
                                (angular_cost(um, vm), (2+lam)/2)):
        assert sp.factor(sp.cancel(evaluated/difference).subs(h, 0)-expected) == 0
    print("Sharp 3/2-order coefficient over all tangent-matched reflected pairs, for all positive bulks l>k.")


def check_many_coatings():
    h, a, c, eta = sp.symbols("H a c eta", nonzero=True)
    z, t, b, e, s, r, u, v = sp.symbols("z t b e s r u v", real=True)
    ref = sp.Matrix([[1/h, a, 0], [a, c-eta, 0], [0, 0, c]]).inv()
    # A signed angular measure of zero mass, with both sine components included.
    g = sp.Matrix([[0, z, t], [z, b, e], [t, e, -b]])
    p, off, j = ref[0, 0], ref[0, 1], ref[1, 1]
    q = j+1/c
    x = -off/q
    value = p-off**2/q
    ratio = value/j
    mat = g*ref*g
    loss = mat[1, 1]+mat[2, 2]-ratio*mat[0, 0]
    square = q*((b-x*z)**2+(e-x*t)**2)+value*(1-1/(c*j))*t*t
    assert sp.factor(loss-square) == 0
    assert sp.factor(value-h*(2*c-eta)/(2*c-eta-h*a*a)) == 0
    matched = g.subs({z: 1, t: 0, b: x, e: 0})
    increment = sp.Matrix([[0, -a*s, u], [-a*s, eta*r, v], [u, v, -eta*r]])
    cubic = -matched*ref*increment*ref*matched
    ell = 2*h*h*a*a*c*(2*c-eta)/((2*c-eta-h*a*a)**2*(c-eta-h*a*a))
    lam = a*x/eta
    assert sp.factor(cubic[1, 1]+cubic[2, 2]-ratio*cubic[0, 0]-ell*(s+r/(2*lam))) == 0
    # Check the noncommutative harmonic-mean expansion with unequal local masses.
    g0 = sp.symbols("g")
    fractions = (Q(2, 9), Q(1, 3), Q(4, 9))
    masses = (Q(3, 5), Q(1, 4), Q(5, 6))
    increments = (sp.Matrix([[0, 1], [1, -1]]), sp.diag(0, 2),
                  sp.Matrix([[0, -2], [-2, 1]]))
    ref = sp.Matrix([[2, 1], [1, 3]])
    inv = ref.inv()
    def mean(terms, weights):
        return sum((w*t for w, t in zip(weights, terms)), sp.zeros(2))
    avg_mass = sum(w*m for w, m in zip(fractions, masses))
    weights = [w*(1-g0*m)/(1-g0*avg_mass) for w, m in zip(fractions, masses)]
    avg = mean(increments, weights)
    centered = [d-avg for d in increments]
    exact = ref+g0*avg-mean([(ref+g0*d).inv() for d in increments], weights).inv()
    quadratic = mean([d*inv*d for d in centered], weights)
    cubic = mean([d*inv*u*inv*d for d, u in zip(centered, increments)], weights)
    for val in (exact-g0**2*quadratic+g0**3*cubic):
        numerator = sp.cancel(val).as_numer_denom()[0]
        assert sp.rem(numerator, g0**4, g0) == 0
    # A replacement law on {0,d} with the same first two moments.
    mu, variance = sp.symbols("mu variance", positive=True)
    d = mu+variance/mu
    weight = mu/d
    assert sp.factor(weight*(d-mu)**2+(1-weight)*mu**2-variance) == 0
    assert sp.factor(weight*d*(d-mu)**2-variance**2/mu) == 0
    print("General angular equality space, cubic loss, unequal-mass harmonic mean and two-point moment reduction.")


def crossed_orthotropic(k, m, l, n, f, g):
    """Compensated root of the three-leaf crossed construction with A=1/2 in the moment formula."""
    a,w,eta = 1/(k+m),1/m,1/m-1/(k+m)
    h,c = 1/(1/(l-k)+a),1/(n-m)+w
    lam = a*a*h*c/(eta*(2*c-eta-h*a*a))
    def green(u,v):
        return sp.Matrix([[a,a*u,0],[a*u,w-eta*v,0],[0,0,w-eta*(1-v)]])
    di = sp.diag(1/(l-k),1/(n-m),1/(n-m))
    def layer(first,second,weight,q):
        shift = (1-g)*green(q,1)
        lhs,rhs = first+shift,second+shift
        delta = lhs-rhs
        middle = compact(((1-weight)*lhs+weight*rhs).inv())
        return compact(weight*first+(1-weight)*second-weight*(1-weight)*delta*middle*delta)
    left,right,stop = green(lam-1,(lam-1)**2),green(1,1),green(-Q(1,2),1)
    wleft = Q(3,4)/(2-lam)
    inner = layer(di+g*left,di+g*right,wleft,-1)
    outer = layer(inner,di+g*stop,Q(2,3),1)
    total = Q(2,3)*(wleft*left+(1-wleft)*right)+stop/3
    grain = compact(sp.diag(k,m,m)+(1-f)*(outer+f*green(0,Q(1,2))-g*total).inv())
    bulk,mix,first,second = grain[0,0],grain[0,1],grain[1,1],grain[2,2]
    bulk = sp.factor(bulk-mix**2/first)
    first = sp.factor(first-mix**2/(grain[0,0]+second))
    return bulk,sp.factor((1/bulk+1/first)*(1/bulk+1/second))


def check_crossed_coatings():
    from verify_planar_matrix_tangents import shifted

    h,a,c,eta = sp.symbols("H a c eta", nonzero=True)
    x = h*a*c/(2*c-eta-h*a*a)
    def p(q):
        return sp.Matrix([[1/h,q*a,0],[q*a,c-eta,0],[0,0,c]]).inv()
    def g(q):
        return a*sp.Matrix([[0,1,0],[1,q*x,0],[0,0,-q*x]])
    p0,g0 = p(1),g(1)
    j = g0*p0*g0
    ratio = sp.factor((j[1,1]+j[2,2])/j[0,0])
    def loss(matrix):
        return matrix[1,1]+matrix[2,2]-ratio*matrix[0,0]
    scale = loss(-g0*p0*sp.Matrix([[0,-a,0],[-a,0,0],[0,0,0]])*p0*g0)
    for q in (1,-1):
        child = g(q)*p(q)*g(q)
        assert sp.factor(loss(child*p0*g0+g0*p0*child)-scale) == 0
    lam,b = sp.symbols("lambda b", positive=True)
    mean = (1-b)/2
    outer_weight = 2*b/(1+b)
    left = (1-mean)/(2-lam)
    weights = (outer_weight*left,outer_weight*(1-left),1-outer_weight)
    us,vs = (lam-1,1,2*mean-1),((lam-1)**2,1,1)
    avg = lambda seq: sp.factor(sum(w*t for w,t in zip(weights,seq)))
    variance = avg(u*u for u in us)
    assert avg(us) == 0 and sp.factor(variance-b*(2-lam-b)) == 0
    assert sp.factor(avg(vs)-(1-lam*b)) == 0
    cubic = sp.factor(variance*(1+(1-2*avg(vs))/(2*lam))+avg(u*u*v for u,v in zip(us,vs))/(2*lam))
    assert sp.factor(cubic-variance*(1+b)+b*(1-lam)**2/2) == 0
    simple_squared = (7-2*lam-2*lam**2)**2/(3-2*lam)**3
    assert sp.factor((cubic**2/variance**3).subs(b,Q(1,2))-simple_squared) == 0
    t = sp.symbols("t", positive=True)
    positive = sp.factor(((1+lam)*(2+lam)-simple_squared).subs(lam,Q(12,25)*t/(1+t)))
    assert all(all(v>0 for v in sp.Poly(part,t).coeffs()) for part in sp.fraction(positive))
    assert sp.factor((2*cubic.diff(b)*variance-3*cubic*variance.diff(b)).subs(lam,Q(1,5))
                     +b*(475*b*b-920*b+333)/125) == 0
    for data, expected, last, bracket in (
            ((1,1,2,2),1141*sp.sqrt(390)/61347,Q(2618585422417,1866637908055),
             (Q("1.36421136"),Q("1.36423152"))),
            ((1,2,2,1),391363*sp.sqrt(390)/22878375,Q(3182527562110,2232267778537),
             (Q("1.36924329"),Q("1.36926165")))):
        k,m,l,n = map(Q,data)
        kstar = shifted(k,l,Q(1,2),m)
        mstar = shifted(m,n,Q(1,2),k*m/(k+2*m))
        bulk,comp = crossed_orthotropic(k,m,l,n,Q(1,2),t)
        curve = (35*bulk-94)/(35*bulk-82) if n>m else 2*(23*bulk-70)/(11*bulk-70)
        diff = sp.factor((comp-(1/bulk+1/curve)**2)/t**3)
        lead_k = sp.factor((bulk-kstar)/t**2).subs(t,0)
        lead_m = diff.subs(t,0)/(2*(1/kstar+1/mstar)/mstar**2)
        assert sp.simplify(abs(lead_m)/abs(lead_k)**Q(3,2)-expected) == 0
        best_b = (92-sp.sqrt(2137))/95
        assert 0<best_b<1
        optimized_sq = (expected**2/simple_squared.subs(lam,Q(1,5))*
                        (cubic**2/variance**3).subs({lam: Q(1,5), b: best_b}))
        ceiling = Q("0.367198") if n>m else Q("0.337725")
        assert sp.simplify(ceiling**2-optimized_sq)>0
        sign = sp.sign(n-m)
        assert bulk.subs(t,Q(5,18)) == last
        target = bulk.subs(t,Q(1,5))
        assert bracket[0]<curve.subs(t,Q(1,5))<bracket[1]
        assert (1/target+1/bracket[1])**2 < comp.subs(t,Q(1,5)) < (1/target+1/bracket[0])**2
        distance = sp.factor(sign*(bulk-kstar))
        b0 = sp.factor(bulk**2*comp-1)
        p0 = sp.factor(sign*(b0*curve**2-2*bulk*curve-bulk**2+b0*expected**2*distance**3))
        q0 = sp.factor(2*(b0*curve-bulk))
        for test in (sign*bulk.diff(t), q0, sp.factor(expected**2*q0*q0*distance**3-p0*p0),
                     curve-1, Q(1,100)-distance):
            nonnegative_on_unit_interval(sp.factor(test.subs(t,Q(5,18)*t)),t)
    print("Crossed normals improve the unrestricted cubic contact, including exact twofold coefficients.")


if __name__ == "__main__":
    check_rotations()
    check_finite_arcs()
    check_single_normal_arcs()
    check_optimized_third_order()
    check_many_coatings()
    check_crossed_coatings()
