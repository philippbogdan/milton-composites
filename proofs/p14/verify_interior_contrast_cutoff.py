"""Exact contrast cutoff of the four spatial tests along the planar interior probe."""

import sympy as sp
from functools import cache

from spatial_four_tests import assemble_test, build_test, mode_energies, split_coefficients
from finite_staircase_sections import shifted
from planar_translation_vertices import inverse_shift

Q = sp.Rational
N = sp.Symbol("n", positive=True)
X, Y = Q(17, 28), Q(1, 21)
A, B = (Q(1, 10), Q(1)), (Q(1), N)
CUT = 63585536*N**4-84784112*N**3-27591375*N**2-1025211*N+46116


def positive(expression, left=Q(0), right=Q(1, 19)):
    """Strict sign on an open interval, allowing a zero or pole at an endpoint."""
    expression = sp.factor(expression)
    assert expression.subs(N, (left+right)/2) > 0
    for factor in sp.fraction(expression):
        poly = sp.Poly(factor, N)
        for end in (left, right):
            linear = sp.Poly(N-end, N)
            while not poly.eval(end):
                poly = poly.exquo(linear)
        assert not poly.count_roots(left, right)
    if left:
        assert expression.subs(N, left) > 0
    assert expression.subs(N, right) > 0


@cache
def symbolic_test(name):
    sample = {N: Q(1, 50)}
    for diff in mode_energies(name, B)-mode_energies(name, A):
        positive(sp.sign(diff.subs(sample))*diff)
    return assemble_test(name, A, B, sign_at=sample)


def lower_shift(n):
    return (n*(-3266816*n**3+3981488*n**2+1537587*n+101304)
            /(-5017600*n**4-1172864*n**3+4697952*n**2+1102173*n+46116))


def lower_envelope():
    """Exact four-test lower shear shift at X=17/28 over this contrast interval."""
    lo, hi = Q(1, 50), Q(13, 500)
    def strict(v):
        positive(v, lo, hi)
    y = lower_shift(N)
    strict(y)
    for name in ('E', 'U', 'S'):
        g = symbolic_test(name)
        strict(g.offset[0, 0]+(X if name in ('E','U') else 1/(9*X)))
        strict(g.offset[1, 1]+(2*y/5 if name == 'E' else 1/(10*y)))
    g = symbolic_test('L')
    d, e = g.offset[0, 0]+1/(9*X), g.offset[1, 1]+2*y/5
    strict(d)
    strict(-e)
    t, v = sp.symbols('t v')
    def chart(m):
        a, b, c, l = split_coefficients(m)
        return a*v+b*t*t+c*t+l
    tau_a, tau_b, _, _ = split_coefficients(g.admissible[0][0])
    strict(-tau_a)
    strict(-tau_b)
    plane = chart(g.admissible[2][0])
    strict(-plane.diff(v))
    cap = sp.factor(-plane.subs(v,0)/plane.diff(v))
    det = chart(g.minors(d,e)[2])
    strict(-det.diff(v))
    quad = sp.Poly(sp.factor(det.subs(v,cap)),t)
    assert quad.degree() == 2 and sp.factor(quad.discriminant()) == 0
    strict(quad.LC())
    vertex = sp.factor(-quad.nth(1)/(2*quad.LC()))
    square = sp.factor(cap.subs(t,vertex))
    point = {t:vertex, v:square}
    strict(square)
    strict(chart(g.axial_slack).subs(point))
    for i, (m, required) in enumerate(g.admissible):
        value = sp.factor(chart(m).subs(point))
        if i == 2:
            assert not required and value == 0
        else:
            strict(value)
    assert lower_shift(Q(1,50)) == Q(4175693771,109419461050)
    assert lower_shift(Q(1,40)) == Q(47393687,1021150120)
    print('Four-test floor in closed form for 1/50 <= n <= 13/500.', flush=True)


def checks():
    n_lo, n_hi = Q(1, 40), Q(13, 500)
    assert CUT.subs(N, n_lo) > 0 > CUT.subs(N, n_hi)
    positive(-sp.diff(CUT, N))
    for name in ('E', 'U', 'S'):
        other = symbolic_test(name)
        for value in other.mean_diagonal(X, Y):
            positive(value, right=n_hi if name == 'E' else Q(1, 19))

    test = symbolic_test('L')
    d, e = test.mean_diagonal(X, Y)
    assert sp.factor(d-Q(61, 612)) == 0
    positive(-e)
    t, v = sp.symbols('t v', real=True)
    def chart(matrix):
        a, b, c, l = split_coefficients(matrix)
        return a*v+b*t**2+c*t+l
    # In the direction (a,b,c), the strict tau constraint rules out c=0.
    # Set c=1, t=b and v=a^2.
    tau_a, tau_b, _, _ = split_coefficients(test.admissible[0][0])
    positive(-tau_a)
    positive(-tau_b)
    plane = chart(test.admissible[2][0])
    positive(-plane.diff(v))
    cap = sp.factor(-plane.subs(v, 0)/plane.diff(v))
    det = chart(test.minors(d, e)[2])
    positive(-det.diff(v))
    quadratic = sp.Poly(sp.factor(det.subs(v, cap)), t)
    assert quadratic.degree() == 2
    positive(quadratic.LC())
    positive(sp.cancel(-quadratic.discriminant()/CUT))
    # The axial slack bounds two squared projections from below. In particular
    # if the slack vanishes, both squared projections and the determinant vanish.
    diff = test.axial_slack-test.admissible[3][0]
    a = sp.factor(diff[0, 0]/test.first[0, 0])
    b = sp.factor(diff[1, 1]/test.rest[1, 1])
    assert (diff-a*test.first-b*test.rest).applyfunc(sp.factor) == sp.zeros(3)
    positive(a)
    positive(b)
    # On the far side of the root the minimum of the quadratic is an
    # admissible translating direction. At the root its axial slack is positive.
    vertex = sp.factor(-quadratic.nth(1)/(2*quadratic.LC()))
    square = sp.factor(cap.subs(t, vertex))
    point = {v: square, t: vertex}
    positive(square, n_lo)
    for index, (matrix, strict) in enumerate(test.admissible):
        value = sp.factor(chart(matrix).subs(point))
        if index == 2:
            assert value == 0 and not strict
        else:
            positive(value, n_lo)
    positive(chart(test.axial_slack).subs(point), n_lo)
    assert sp.Poly(CUT, N).count_roots(Q('0.025750'), Q('0.025752')) == 1
    for n in (Q(1, 54), Q(1, 50), n_lo, n_hi, Q(1, 19)):
        assert all(build_test(name, A, (1, n)).accepts(X, Y)
                   for name in ('E', 'U', 'S', 'L')) == (CUT.subs(N, n) >= 0)
    print("Four-test cutoff", sp.nsolve(CUT, (n_lo, n_hi)), flush=True)


def fiftyfold_retest():
    f, n, k = Q(1, 2), Q(1, 50), Q(3, 8)
    m0 = Q(431799304421, 5997961890650)
    y0 = inverse_shift(f, 1, n, m0)
    test = build_test('L', A, (1, n))
    d, e = test.mean_diagonal(X, y0)
    t, v = sp.symbols('t v')
    def chart(matrix):
        a, b, c, l = split_coefficients(matrix)
        return a*v+b*t**2+c*t+l
    plane = chart(test.admissible[2][0])
    cap = -plane.subs(v, 0)/plane.diff(v)
    det = sp.factor(chart(test.minors(d, e)[2]).subs(v, cap))
    assert det == 61*(68940056*t+205035)**2/Q(370314847199178000)
    vertex = -Q(205035, 68940056)
    where = {t: vertex, v: cap.subs(t, vertex)}
    assert where[v] > 0 and test.accepts(X, y0)
    for j, (mat, _) in enumerate(test.admissible):
        value = chart(mat).subs(where)
        assert (value == 0 if j == 2 else value > 0)
    h, u, w = [chart(mat).subs(where) for mat in
               (test.axial_slack, test.first, test.rest)]
    assert min(h, u, w, d) > 0
    load_squared = u*w/(6*h*d+u)**2
    # B is the shear-soft phase. The Schur complement allows the scalar
    # fluctuation of the five strain loadings to vary freely.
    ref = sp.diag(1/(9*A[0]), 2*A[1]/5)
    base_b = sp.diag(Q(1, 9), 2*n/5)-test.offset
    for base in (ref-test.offset, base_b):
        assert base[0, 1] == 0 and base[1, 1] > w/(6*h)
        assert base[0, 0]-u/(6*h)-u*w/(36*h*h*(base[1, 1]-w/(6*h))) > 0
    gamma = base_b[0, 0]-u/(6*h)-u*w/(36*h*h*(base_b[1, 1]-w/(6*h)))
    def traces(k0, x1, x2):
        return (k0+X)/(x1+X), (k0+X)/(x2+X)
    a, b = traces(k, A[0], 1)
    trace_jump = 3*(A[0]*a-b)
    variance = f*(1-f)*Q(2, 5)*trace_jump**2/(load_squared*9*gamma)
    new_bulk = shifted(f, A[0], Q(1, 2), X)
    a2, b2 = traces(new_bulk, A[0], Q(1, 2))
    beta = variance*((a2-b2)/(a-b))**2
    assert new_bulk == Q(65, 254)
    assert beta == Q(377229892396291418985375568347935530,
                     392601838878353834393133667054938633)
    for m, lo in ((Q(93, 1171), Q('0.2468189942')), (m0+Q(1, 10**5), Q('0.2558934866'))):
        bound = new_bulk-beta*(inverse_shift(f, 1, n, m)-y0)
        assert lo < bound < lo+Q(1, 10**10)
    print("Fiftyfold pressure-variance and bulk-retest coefficients passed.", flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checks()
    lower_envelope()
    fiftyfold_retest()
