"""Exact paired strain-stress moment certificates for the spatial interior probe."""

from functools import cache
from pathlib import Path

import json
import numpy as np
import sympy as sp

from attainable import IDENTITY, coordinates
from finite_staircase_sections import shifted
from spatial_translation_certificate import invariant_forms
from verify_bounds import LOADS, translation_maps

Q = sp.Rational
ARCHIVE = Path(__file__).with_name("spatial_translation_probe_moments.json")


@cache
def invariant_pairs():
    """All symmetric invariant forms on two copies of the six-load field space."""
    symmetric = list(invariant_forms())
    maps, scalar_maps = zip(*(translation_maps(*row) for row in sp.eye(3).tolist()))
    scalar = scalar_maps[0]
    cross = symmetric+[scalar.row(0).T*scalar.row(1)-scalar.row(1).T*scalar.row(0)]
    cross += [maps[i].T*maps[j]-maps[j].T*maps[i] for i, j in ((0, 1), (0, 2), (1, 2))]
    zero = sp.zeros(36)
    return ([sp.diag(a, zero) for a in symmetric]+[sp.diag(zero, a) for a in symmetric]
            +[zero.row_join(a).col_join(a.T.row_join(zero)) for a in cross])


def constitutive(k, m):
    """Map Cartesian strain components to Cartesian stress components on each load."""
    matrix = 2*m*sp.eye(6)+(k-2*m/3)*IDENTITY*IDENTITY.T
    return sp.diag(*[matrix]*6)


@cache
def moment_equations(soft_shear=Q(1, 50)):
    # Three wave components per load for the normal e_3.
    wave = [6*j+i for j in range(6) for i in (2, 4, 5)]
    wave += [36+6*j+i for j in range(6) for i in (0, 1, 3)]
    first = sp.eye(36).col_join(constitutive(Q(1, 10), sp.S.One))
    second = sp.eye(36).col_join(constitutive(sp.S.One, soft_shear))
    rows = [(t.extract(wave, wave), -first.T*t*first, -second.T*t*second) for t in invariant_pairs()]
    assert len(rows) == 40
    return rows


def right_side(x, y):
    strain = sp.Matrix.vstack(IDENTITY, *(coordinates(d) for d in LOADS))
    mean = strain.col_join(-constitutive(x, y)*strain)
    return sp.Matrix([(mean.T*t*mean)[0] for t in invariant_pairs()])


def coefficient_columns(locations, rows):
    return sp.Matrix([[(1 if i == j else 2)*row[block][i, j] for block, i, j in locations]
                      for row in rows])


def check_positive(matrix):
    """Positive definiteness by fraction-free symmetric elimination on integers."""
    den = sp.ilcm(*(v.q for v in matrix))
    a = np.array([[int(den*x) for x in row] for row in matrix.tolist()], dtype=object)
    previous = 1
    assert np.array_equal(a, a.T)
    for size in range(matrix.rows, 1, -1):
        pivot = a[0, 0]
        assert pivot > 0
        num = pivot*a[1:, 1:]-a[1:, :1]@a[:1, 1:]
        assert np.all(num % previous == 0)
        a = num//previous
        previous = pivot
    assert a[0, 0] > 0


def decode(encoded, unit, sizes):
    matrices = []
    for triples, size in zip(encoded, sizes, strict=True):
        matrix = sp.zeros(size)
        for i, j, value in triples:
            assert 0 <= i <= j < size and matrix[i, j] == 0 and value
            matrix[i, j] = matrix[j, i] = Q(value, unit)
        matrices.append(matrix)
    assert len(matrices) == 3
    return matrices


def contraction(matrices, rows):
    return sp.Matrix([sum(sum(a[i, j]*m[i, j] for i, j in a.todok()) for a, m in zip(row, matrices))
                      for row in rows])


def restore(encoded, unit, rows, rhs, pivots, active_rows):
    sizes = [m.rows for m in rows[0]]
    matrices = decode(encoded, unit, sizes)
    a = coefficient_columns(pivots, [rows[j] for j in active_rows])
    error = rhs-contraction(matrices, rows)
    delta = a.inv()*error[active_rows, :]
    for (block, i, j), value in zip(pivots, delta, strict=True):
        m = matrices[block]
        m[i, j] += value
        m[j, i] = m[i, j]
    assert contraction(matrices, rows) == rhs
    for m in matrices:
        check_positive(m)
    return matrices


def endpoint(case, rows):
    x, y = Q(case["bulk_shift"]), Q(case["shear_shift"])
    bases = []
    for item in case["basis"]:
        basis = sp.zeros(36, item["cols"])
        for i, j, value in item["entries"]:
            assert basis[i, j] == 0
            basis[i, j] = Q(value)
        bases.append(basis)
    subrows = [[b.T*t*b for b, t in zip(bases, row)] for row in rows]
    matrices = restore(case["symmetric_matrices"], case["unit"], subrows, right_side(x, y),
                       case["adjustable_entries"], case["independent_rows"])
    full = [b*m*b.T for b, m in zip(bases, matrices)]
    assert contraction(full, rows) == right_side(x, y)
    return x, y, full


def checks():
    from spatial_four_tests import exact_four_test_fiber

    source = json.loads(ARCHIVE.read_text())
    rows = moment_equations()
    x, low, left = endpoint(source["floor"], rows)
    xx, high, right = endpoint(source["ceiling"], rows)
    assert x == xx == Q(17, 28) and low < high
    a, b, f = (Q(1, 10), sp.S.One), (sp.S.One, Q(1, 50)), Q(1, 2)
    k = shifted(f, b[0], a[0], x)
    limits = tuple(shifted(f, b[1], a[1], y) for y in (low, high))
    assert k == Q(3, 8)
    assert limits == (Q(431799304421, 5997961890650), Q(116606887183, 377038776663))
    assert exact_four_test_fiber(a, b, f, k) == limits
    # At intermediate t the squared mean has three quadratic Bernstein
    # coefficients. The middle one need only be a difference of covariances.
    target = 2*right_side(x, (low+high)/2)-(right_side(x, low)+right_side(x, high))/2
    middle = restore(source["middle"], source["unit"], rows, target,
                     source["adjustable_entries"], list(range(len(rows))))
    # Reconstruct at the exact proposed point as an additional check.
    y0 = Q(1, 21)
    t = (y0-low)/(high-low)
    assert 0 < t < 1 and shifted(f, b[1], a[1], y0) == Q(93, 1171)
    probe = [(1-t)**2*l+2*t*(1-t)*m+t**2*r for l, m, r in zip(left, middle, right)]
    assert contraction(probe, rows) == right_side(x, y0)
    # The same shift pair in the open physical contrast interval.
    near = moment_equations(Q(1, 40))
    restore(source["fortyfold"], source["unit"], near, right_side(x, y0),
            source["adjustable_entries"], list(range(len(near))))
    assert shifted(f, Q(1, 40), 1, y0) == Q(83, 941)
    assert exact_four_test_fiber(a, (sp.S.One, Q(1, 40)), f, k) == (
        Q(442826823, 5073183320), Q(40508400047, 129231783692))
    print("All finite quadratic translations have the exact fiftyfold shear interval", limits, flush=True)
    print("The two positive semidefinite endpoints and the positive definite middle coefficient passed.", flush=True)
    print("Every finite quadratic translation also admits the fortyfold probe (3/8, 83/941).", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checks()
