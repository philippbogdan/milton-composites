"""Exact matrix and scalar certificates for the coupled spatial translation inequalities."""
from functools import lru_cache

import sympy as sp
from sympy.polys.fields import field

Q = sp.Rational
t, x = sp.symbols("t x")
R, _ = field("t", sp.QQ)
I = sp.eye(3)
components = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]


def basis_matrix(i, j):
    E = sp.zeros(3)
    E[i, j] = E[j, i] = 1
    return E


basis = [basis_matrix(i, j) for i, j in components]
loads = [sp.diag(1, -1, 0), sp.diag(1, 1, -2), *basis[3:]]
weights = [1 / D.norm()**2 for D in loads]


def dev(A):
    return A - A.trace()*I/3


def phase(k, upper, scale_squared):
    trace = sp.Matrix([E.trace() for E in basis])
    shape = sp.Matrix([[sp.trace(dev(E)*dev(F)) for F in basis] for E in basis])
    C = k*trace*trace.T + 2*k*shape
    S = (trace*trace.T)/(9*k) + shape/(2*k)
    single, family = (C, S) if upper else (S, C)
    return sp.diag(scale_squared*single, *[w*family for w in weights])


def maps():
    # U/b after rescaling the first field. Output uses nine Cartesian entries.
    columns = [dev(E).reshape(9, 1) for E in basis]
    scalars = [(E.trace(), 0) for E in basis]
    for D, w in zip(loads, weights):
        for E in basis:
            U = E.trace()*D + t*dev((D*dev(E)+dev(E)*D)/2)
            columns.append(w*U.reshape(9, 1))
            scalars.append((0, w*sp.trace(D*E)))
    return sp.Matrix.hstack(*columns), sp.Matrix(scalars).T


@lru_cache(maxsize=None)
def polynomial_positive(poly, v, lo, hi):
    """Prove strict positivity on a closed rational interval by Sturm counts."""
    p = sp.Poly(poly, v, domain=sp.QQ)
    return p.eval(lo)>0 and p.eval(hi)>0 and p.count_roots(lo, hi)==0


def strictly_positive(expr, v, lo, hi):
    num, den = sp.fraction(sp.cancel(expr))
    if den.subs(v, lo)<0:
        num, den = -num, -den
    assert polynomial_positive(num, v, lo, hi), (num, lo, hi)
    assert polynomial_positive(den, v, lo, hi), (den, lo, hi)


def psd(matrix, lo, hi):
    """Diagonal congruence over Q(t), including identically zero rows."""
    assert matrix == matrix.T
    rows = [[R.from_expr(v) for v in row] for row in matrix.tolist()]
    rank = 0
    while rows:
        pivot = rows[0][0]
        if pivot:
            strictly_positive(pivot.as_expr(), t, lo, hi)
            rank += 1
            rows = [[rows[i][j] - rows[i][0]*rows[0][j]/pivot
                     for j in range(1, len(rows))] for i in range(1, len(rows))]
        else:
            assert not any(rows[0]) and not any(row[0] for row in rows)
            rows = [row[1:] for row in rows[1:]]
    return rank


def embedding():
    G = sp.zeros(36, 2)
    G[:3, 0] = sp.ones(3, 1)/3
    for j, D in enumerate(loads, 1):
        G[6*j:6*j+6, 1] = sp.Matrix([D[i, k] for i, k in components])/5
    return G


def run(upper):
    lower_x, upper_x = Q(4, 3), Q(8, 3)
    if upper:
        radius = 21/(2*(47*t**2-36*t+405))
        a2 = 2*(1+(18+7*t**2/3)*radius)
        lambda0 = 16*(3-t)**2*radius/17
        alpha, beta = 2, -(18+11*t)/17
        base = sp.diag(Q(14, 3), Q(7, 68))
        direction = (121*x+16)/(20*(x+1))
        bound = 6*(1043*x**2-158*x-256)/(1821*x**2+3004*x+448)
        interval = (Q(19, 5), Q(254, 55))
    else:
        radius = 168/(107*t**2-96*t+312)
        a2 = (1+(1+7*t**2/24)*radius)/4
        lambda0 = (6+t)**2*radius/108
        alpha, beta = -1, (12+11*t)/18
        base = sp.diag(Q(7, 36), Q(7, 9))
        direction = 8*(73-9*x)/(316-87*x)
        bound = (459*x**2-1896*x-1960)/(81*x**2+786*x-5080)
        interval = (Q(61, 25), Q(14, 3))
    assert (direction.subs(x, lower_x), direction.subs(x, upper_x)) == interval
    strictly_positive(sp.diff(direction,x), x, lower_x, upper_x)
    for expr in (radius, a2, 1-lambda0):
        strictly_positive(expr, t, *interval)
    scale2 = sp.cancel(radius/a2)
    v = sp.Matrix([alpha,beta])
    B = sp.diag(scale2*base[0,0],base[1,1])-radius*v*v.T/(6*(1-lambda0))
    U, P = maps()
    ref = phase(2 if upper else 1, upper, scale2)
    other = phase(1 if upper else 2, upper, scale2)
    penalty = radius*U.T*U + P.T*B*P
    psd(B, *interval)
    rank_other = psd(other-ref+penalty, *interval)
    first, rest = ([2,4,5],[0,1,3]) if upper else ([0,1,3],[2,4,5])
    indices = first + [6*j+k for j in range(1,6) for k in rest]
    rank_wave = psd((ref-penalty).extract(indices, indices), *interval)
    assert rank_other == 31 and rank_wave == 14, (rank_other,rank_wave)

    G = embedding()
    assert U*G == sp.zeros(9,2) and P*G == sp.eye(2)
    T0 = (G.T*ref*G-B).applyfunc(sp.factor)
    y = sp.symbols("y")
    tested = (T0 + (sp.diag(scale2*x,1/(10*y)) if upper else
                    sp.diag(scale2/(9*x),2*y/5))).applyfunc(sp.factor)
    tested = tested.subs(t,direction).applyfunc(sp.factor)
    strictly_positive(tested[0,0], x, lower_x, upper_x)
    strictly_positive(bound, x, lower_x, upper_x)
    at_boundary = tested.subs(y,bound).applyfunc(sp.factor)
    assert sp.factor(at_boundary[0, 0]*at_boundary[1, 1]-at_boundary[0, 1]**2) == 0
    # The determinant rises with 1/y (upper) or y (lower).
    variable = 1/y if upper else y
    slope = sp.diff(tested[1,1], y)/sp.diff(variable, y)
    assert sp.cancel(slope - (Q(1,10) if upper else Q(2,5))) == 0
    u, v = 3-8/(3*x), Q(3,2)-3*x/8
    comparison = (208*u+15*u**2)/(160+46*u) if upper else (15+104*v)/(46*v+80*v**2)
    # The original three-point formulas use the unnormalized shear parameter.
    alpha, beta = (32+5*u)/21, (16+5*v)/21
    original = ((39*alpha*u-5*u**2)/(6*(u+5*alpha)) if upper
                else (227*v+45*beta)/(6*(25*v**2+23*beta*v)))
    assert sp.cancel(comparison-original) == 0
    example_x = Q(16,9) if upper else Q(2)
    assert comparison.subs(x,example_x) == (Q(1383,916) if upper else Q(62,53))
    gap = (comparison-bound if upper else bound-comparison)
    strictly_positive(sp.cancel(gap/((x-lower_x)*(upper_x-x))),x,lower_x,upper_x)
    expected = Q(1397,974) if upper else Q(979,796)
    assert bound.subs(x,Q(16,9) if upper else 2)==expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    run(True)
    run(False)
