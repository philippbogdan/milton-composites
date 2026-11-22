"""Positive rank-one certificates for the full translation comparison at a spatial bulk shift."""

from pathlib import Path
import json

import sympy as sp

from spatial_four_tests import mode_energies, split_coefficients
from verify_interior_contrast_cutoff import A, B, CUT, N, lower_shift, symbolic_test
from verify_translation_probe_moments import Q, moment_equations, right_side
from verify_translation_probe_supports import X

ARCHIVE = Path(__file__).with_name('spatial_translation_contrast_branch.json')
LOW_STOP = (321126400*N**7+2641264640*N**6-859436032*N**5-2078259104*N**4
            -21457812*N**3+133832511*N**2+14454477*N+381024)
HIGH_STOP = (43963823770*N**4-1076010696455*N**3+97764203077*N**2
             +798074509545*N-36312626025)
STOPS = {'L': (LOW_STOP, Q('.29404'), Q('.29405')),
         'U': (HIGH_STOP, Q('.04537'), Q('.04538'))}


def upper_shift(n):
    return 3*(100726*n**2-199699*n+1157445)/(2*(-7039924*n**2+3329161*n+2457945))


def on_branch(value, name, allow_zero=False):
    """Verify a rational sign through the first root of the indicated stopping polynomial."""
    stop, left, right = STOPS[name]
    poly = sp.Poly(stop, N)
    value = sp.factor(value)
    assert value.subs(N, Q(1, 40)) > 0
    for i, factor in enumerate(sp.fraction(value)):
        p = sp.Poly(factor, N)
        while p.eval(0) == 0:
            p = p.exquo(sp.Poly(N, N))
        if i == 0 and allow_zero:
            common = p.gcd(poly)
            while common.degree() > 0:
                p = p.exquo(common)
                common = p.gcd(poly)
        assert p.count_roots(0, right) == 0
    assert Q(1, 40) < left


def direction(name):
    if name == 'L':
        den = 1280*N**4+5616*N**3-3833*N**2-1362*N-54
        t = 9*N*(5376*N**2+536*N+9)/(16*den)
        square = N*LOW_STOP/(384*den**2)
        return lower_shift(N), t, square
    den = 90155*N**2-11288*N-63495
    t = 21*N*(1816*N+765)/den
    square = 98*N**3*(1312771859*N**3-800317087*N**2-914493376*N+418917060)/(3*den**2)
    return upper_shift(N), t, square


def supporting_test(name):
    stop, left, right = STOPS[name]
    poly = sp.Poly(stop, N)
    assert poly.count_roots(0, left) == 0 and poly.count_roots(left, right) == 1
    assert poly.gcd(poly.diff()).degree() == 0
    g = symbolic_test(name)
    for diff in mode_energies(name, B)-mode_energies(name, A):
        on_branch(sp.sign(diff.subs(N, Q(1, 40)))*diff, name)
    y, t, v = direction(name)
    def at(matrix):
        a, b, c, d = split_coefficients(matrix)
        return sp.factor(a*v+b*t*t+c*t+d)
    on_branch(y, name)
    on_branch(v, name, name == 'L')
    for matrix, strict in g.admissible:
        val = at(matrix)
        if val == 0:
            assert not strict
        else:
            on_branch(val, name, not strict)
    d = g.offset[0,0]+(1/(9*X) if name == 'L' else X)
    e = g.offset[1,1]+(2*y/5 if name == 'L' else 1/(10*y))
    first, _, det = g.minors(d, e)
    on_branch(at(g.axial_slack), name)
    on_branch(at(first), name)
    assert at(det) == 0
    return y


def polynomial(coefficients):
    return sp.Poly.from_list(coefficients, N, domain=sp.ZZ).as_expr()


def moment_certificate(case, name, y):
    # Each vector is on the wave (block zero) or one phase strain space.
    # Its outer product is positive semidefinite in the ordinary coordinates.
    blocks = (0, 0, 1, 2, 2, 2) if name == 'L' else (0, 0, 1, 1, 1, 1, 2)
    rows = moment_equations(N)
    columns, weights = [], []
    for block, entries, fraction in zip(blocks, case['vectors'], case['weights'], strict=True):
        u = sp.zeros(36, 1)
        for index, coeffs in entries:
            assert 0 <= index < 36 and u[index] == 0 and coeffs[0]
            u[index] = polynomial(coeffs)
        weight = polynomial(fraction[0])/polynomial(fraction[1])
        on_branch(weight, name)
        weights.append(weight)
        columns.append(sp.Matrix([sp.expand((u.T*r[block]*u)[0]) for r in rows]))
    rhs = right_side(X, y)
    den = sp.lcm([sp.denom(w) for w in weights]+[sp.denom(sp.factor(y))**2])
    lhs = sp.Matrix.hstack(*columns)*sp.Matrix([sp.cancel(den*w) for w in weights])
    residual = lhs-rhs.applyfunc(lambda z: sp.cancel(den*z))
    assert len(residual) == 40 and all(sp.Poly(z, N).is_zero for z in residual)


def checks():
    data = json.loads(ARCHIVE.read_text())
    low, high = (supporting_test(name) for name in ('L', 'U'))
    for name, y in (('L', low), ('U', high)):
        moment_certificate(data[name], name, y)
    on_branch(high-low, 'U')
    on_branch(high-Q(1, 21), 'U')
    # At the quartic the planar common-shear shift crosses the exact lower branch.
    ratio = sp.factor((Q(1, 21)-low)/CUT)
    on_branch(ratio, 'L')
    assert upper_shift(Q(1,50)) == Q(2162796207,3152140313)
    assert upper_shift(Q(1,40)) == Q(922012383,1352946172)
    print('Full finite quadratic comparison: both exact branches through n =',
          sp.nsolve(HIGH_STOP, (Q('.04537'), Q('.04538'))), flush=True)
    print('The exact all-loading lower branch continues through n =',
          sp.nsolve(LOW_STOP, (Q('.29404'), Q('.29405'))), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    checks()
