"""Exact primal and dual certificates for the two soft-cubic moment slopes (L2)."""

import sympy as sp

R = sp.Rational


def angular_forms():
    """The five rotation-order projectors as bilinear forms on traceless load maps."""
    basis = [sp.diag(1, -1, 0), sp.diag(1, 1, -2)]
    rotations = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        shear, rotation = sp.zeros(3), sp.zeros(3)
        shear[i, j] = shear[j, i] = 1
        rotation[i, j], rotation[j, i] = 1, -1
        basis.append(shear)
        rotations.append(rotation)
    g = sp.diag(*[(a*a).trace() for a in basis])
    metric = sp.kronecker_product(g, g)
    casimir = sp.zeros(25)
    for w in rotations:
        j = g.inv()*sp.Matrix(5, 5, lambda i, k: (basis[i]*(w*basis[k]-basis[k]*w)).trace())
        action = sp.kronecker_product(j, sp.eye(5))+sp.kronecker_product(sp.eye(5), j)
        casimir -= action*action
    eigenvalues = [j*(j+1) for j in range(5)]
    forms = []
    for value in eigenvalues:
        p = sp.eye(25)
        for other in eigenvalues:
            if other != value:
                p = p*(casimir-other*sp.eye(25))/(value-other)
        assert p*p == p and (metric*p).is_symmetric()
        forms.append(metric*p)
    assert sum(forms, sp.zeros(25)) == metric
    return forms, metric


def reduced(x):
    return sp.expand(sp.radsimp(x))


def psd_rank(a):
    """Exact Schur elimination in Q or Q(sqrt(7)), including singular blocks."""
    a = a.applyfunc(reduced)
    rank = 0
    while a.rows:
        pivot = a[0, 0]
        col, tail = a[1:, 0], a[1:, 1:]
        if pivot == 0:
            assert col.is_zero_matrix
            a = tail
        else:
            assert pivot.is_positive is True, pivot
            a = (tail-col*col.T/pivot).applyfunc(reduced)
            rank += 1
    return rank


def restrict(a, rows):
    indices = [5*i+j for i in rows for j in range(5)]
    return a.extract(indices, indices)


def unit(i, j):
    v = sp.zeros(25, 1)
    v[5*i+j] = 1
    return v


def power(form, data):
    return reduced(sum(weight*v.dot(form*v) for weight, v in data))


def check_moments(kind, forms, metric):
    w34 = unit(3, 0)-unit(4, 2)
    w24 = unit(3, 3)-unit(4, 4)
    if kind == 'diagonal':
        rows = (0, 1)
        y = (4, 2, R(5, 3), 1, -1)
        material = [(R(25, 4), unit(0, 0)/2+unit(1, 1)/6), (R(5, 16), unit(0, 1)-unit(1, 0))]
        waves = [(R(15, 8), w34)]
        ranks = (8, 8)
    else:
        rows = (2, 3, 4)
        t = (sp.sqrt(7)-1)/2
        y = ((5+2*t)/3, 1, 4*t/3, t, -t)
        b = 5/(12*sp.sqrt(7))
        soft_identity = (unit(2, 2)+unit(3, 3)+unit(4, 4))/2
        v = unit(2, 1)+t*(unit(3, 4)+unit(4, 3))
        material = [(R(25, 9), soft_identity), (b, v)]
        waves = [(3*b/2, w34), (b*(1+t)**2, w24)]
        ranks = (11, 6)
    translation = sum((z*f for z, f in zip(y, forms)), sp.zeros(25))
    assert (psd_rank(restrict(metric-translation, rows)), psd_rank(restrict(translation, (3, 4)))) == ranks
    for atoms, allowed in ((material, rows), (waves, (3, 4))):
        for weight, v in atoms:
            assert weight.is_positive and all(v[i] == 0 or i//5 in allowed for i in range(25))
    differences = [reduced(power(f, material)-power(f, waves)) for f in forms]
    assert differences == [5, 0, 0, 0, 0]
    assert reduced(power(metric, material)/5-y[0]) == 0
    print(f'{kind} soft: exact limiting quadratic coefficient for 2*mu/delta = {sp.expand(y[0])}')


if __name__ == '__main__':
    forms, metric = angular_forms()
    for kind in ('off-diagonal', 'diagonal'):
        check_moments(kind, forms, metric)
