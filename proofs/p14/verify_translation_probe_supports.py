"""Determine the required phase and wave covariance supports at both fiftyfold endpoints."""

import json
from functools import cache

import sympy as sp

from attainable import GRAM, IDENTITY, coordinates
from angular_shear_sections import conditional_shifts
from finite_staircase_sections import shifted
from spatial_four_tests import build_test, field_maps
from spatial_grain_bulks import twofold_assembly_bulk_interval
from spatial_translation_certificate import phase_and_wave
from verify_bounds import LOADS, TENSORS, WEIGHTS
from verify_translation_probe_moments import (ARCHIVE, Q, check_positive, constitutive,
                                               endpoint, moment_equations)

X = Q(17, 28)
PHASES = ((Q(1, 10), sp.S.One), (sp.S.One, Q(1, 50)))
DATA = (
    ('L', 'floor', Q(4175693771, 109419461050), -Q(205035, 68940056),
     Q(235397063705741, 42774581891548224), (3, 5, 21), (2, 1, 3)),
    ('U', 'ceiling', Q(2162796207, 3152140313), -Q(120198, 22744535),
     Q(50039695977509, 1939927021373343750), (3, 24, 5), (2, 4, 1)),
)


def independent_columns(m):
    return m[:, m.to_DM().rref()[1]]


@cache
def generators():
    basis = sp.Matrix.hstack(IDENTITY, *(coordinates(e) for e in LOADS))
    out = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        omega = sp.zeros(3)
        omega[i, j], omega[j, i] = 1, -1
        rot = sp.Matrix.hstack(*(coordinates(omega*e-e*omega) for e in TENSORS))
        field = (sp.kronecker_product(sp.eye(6), rot)
                 -sp.kronecker_product((basis.inv()*rot*basis).T, sp.eye(6)))
        out.append(sp.diag(field, field))
    return out


def invariant_span(m):
    old = independent_columns(m)
    while True:
        new = independent_columns(sp.Matrix.hstack(old, *(g*old for g in generators())))
        if new.cols == old.cols:
            return old
        old = new


def restrict(basis, embedding, space):
    null = space.T.to_DM().nullspace().to_Matrix()
    constraints = null*embedding*basis
    return basis*sp.Matrix.hstack(*constraints.nullspace())


def shear_weights(matrices):
    """Phase fluctuation trace and deviator energies per canonical shear loading."""
    trace = IDENTITY*IDENTITY.T
    out = []
    for p in matrices:
        for form in (trace/2, GRAM-trace/3):
            out.append(sum(w*(form*p[6*j:6*j+6, 6*j:6*j+6]).trace()
                           for j, w in enumerate(WEIGHTS, 1))/5)
    return sp.Matrix(out)


def exposing_forms(name, y, t, square, phases=PHASES):
    """The active six-field translation, rescaled to the paired canonical loading."""
    a, b = phases
    first, other = (a,b) if name == 'L' else (b,a)
    test = build_test(name, a, b)
    hydro, _ = test.mean_diagonal(X, y)
    reference, allowed = phase_and_wave(name, *first)
    opposite, _ = phase_and_wave(name, *other)
    maps, scalar, remainder = field_maps()
    correction = 2*(b[1]-a[1]) if name == 'L' else 1/(2*a[1])-1/(2*b[1])
    base = reference+correction*remainder
    wave = base.extract(allowed, allowed)
    scalars = scalar[:, allowed]
    inverse = wave.inv()
    penalty = (scalars*inverse*scalars.T).inv()
    lift = inverse*scalars.T*penalty
    axial = sp.diag(-1, -1, 2).reshape(9, 1)
    first_mode = (axial.T*maps[0][:, allowed]*lift)[0, 0]
    last_mode = (axial.T*(t*maps[1]+maps[2])[:, allowed]*lift)[0, 1]
    def value(m):
        z = sp.Matrix([t, 1])
        return m[0, 0]*square+(z.T*m[1:, 1:]*z)[0]
    slack = value(test.axial_slack)
    assert first_mode**2*square == value(test.first) and last_mode**2 == value(test.rest)
    ratio = first_mode*last_mode/(6*slack*hydro+first_mode**2*square)
    hydro_weight, shear_weight = ((ratio/(9*X), Q(1, 5)) if name == 'L'
                                  else (-ratio/3, -1/(10*y)))
    def scale(m):
        assert m[:6, 6:] == sp.zeros(6, 30) and m == m.T
        return sp.diag(square*hydro_weight**2*m[:6, :6], shear_weight**2*m[6:, 6:])
    w = sp.Matrix([square*hydro_weight*first_mode, shear_weight*last_mode])
    scalar_penalty = sp.diag(square*hydro_weight**2*penalty[0, 0], shear_weight**2*penalty[1, 1])
    scalar_penalty -= w*w.T/(6*slack)
    tensor_mode = square*hydro_weight*maps[0]+shear_weight*(t*maps[1]+maps[2])
    translation = scale(base)-tensor_mode.T*tensor_mode/value(test.admissible[0][0])
    translation -= scalar.T*scalar_penalty*scalar
    select = sp.zeros(36, 72)
    if name == 'L':
        select[:6, 36:42], select[6:, 6:36] = sp.eye(6), sp.eye(30)
    else:
        select[:6, :6], select[6:, 42:] = sp.eye(6), sp.eye(30)
    indices = [6*j+i for j in range(6) for i in (2, 4, 5)]
    indices += [36+6*j+i for j in range(6) for i in (0, 1, 3)]
    wave_map = sp.eye(72)[:, indices]
    graphs = [sp.eye(36).col_join(constitutive(*phase)) for phase in phases]
    wave_select = select*wave_map
    forms = [wave_select.T*translation*wave_select]
    for graph, phase in zip(graphs, (reference, opposite) if name == 'L' else (opposite, reference)):
        m = select*graph
        forms.append(m.T*(scale(phase)-translation)*m)
    strain = sp.Matrix.vstack(IDENTITY, *(coordinates(d) for d in LOADS))
    mean = strain.col_join(-constitutive(X, y)*strain)
    energy = 9*X*square*hydro_weight**2+10*y*shear_weight**2
    assert ((select*mean).T*translation*(select*mean))[0]+energy == 0
    for m in forms:
        idx = list(m.to_DM().rref()[1])
        check_positive(m.extract(idx, idx))
    return forms, [wave_map]+graphs, mean


def expose(name, y, t, square, phases=PHASES):
    forms, maps, mean = exposing_forms(name, y, t, square, phases)
    return [sp.Matrix.hstack(*m.nullspace()) for m in forms], maps, mean


def stabilized_supports(name, y, t, square, phases=PHASES):
    bases, maps, mean = expose(name, y, t, square, phases)
    for _ in range(10):
        w, a, b = (m*s for m, s in zip(maps, bases))
        waves = invariant_span(w)
        phase_span = invariant_span(sp.Matrix.hstack(mean, a, b))
        assert independent_columns(waves.row_join(mean)).cols == waves.cols
        new = [restrict(basis, m, span) for basis, m, span in zip(bases, maps, (phase_span, waves, waves))]
        if all(l.cols == r.cols for l, r in zip(bases, new)):
            return bases, maps
        bases = new
    raise ArithmeticError('Equality-support reduction did not stabilize')


def checks():
    archive = json.loads(ARCHIVE.read_text())
    rows = moment_equations()
    for name, key, y, t, square, dimensions, ranks in DATA:
        bases, maps = stabilized_supports(name, y, t, square)
        assert tuple(b.cols for b in bases) == dimensions
        for basis, raw in zip(bases, archive[key]["basis"]):
            supplied = sp.zeros(36, raw["cols"])
            for i, j, v in raw["entries"]:
                supplied[i, j] = Q(v)
            assert supplied.cols == basis.cols == independent_columns(supplied).cols
            assert independent_columns(basis.row_join(supplied)).cols == basis.cols
        images = [sp.Matrix([list(b.T*row[j]*b) for row in rows]) for j, b in enumerate(bases)]
        assert tuple(m.to_DM().rank() for m in images) == ranks
        assert sp.Matrix.hstack(*images).to_DM().rank() == sum(ranks)
        # On a hydrostatic load the lower face has longitudinal strain, the
        # upper face equal transverse stresses with no transverse shear.
        wave = bases[0]
        scalar = field_maps()[1]
        all_scalars = sp.diag(scalar, scalar)
        assert all((all_scalars*graph*basis).is_zero_matrix
                   for graph, basis in zip(maps[1:], bases[1:]))
        m, n = PHASES[0][1], PHASES[1][1]
        if name == 'L':
            assert wave[1:3, :] == sp.zeros(2, wave.cols)
            z = (m-3*X/4)/(m-n)
            swap = 4*((1-z)*n+z*m)/3
            assert z == Q(1525, 2744)
            assert shifted(Q(1, 2), 1, Q(1, 10), swap) == Q(2399, 6080)
            z4 = Q(1232898481545549012, 1596977132533778387)
            bound = 0
        else:
            assert wave.row(18) == wave.row(19) and wave.row(20) == sp.zeros(1, wave.cols)
            z = (4/(3*X)-1/m)/(1/n-1/m)
            swap = 4/(3*((1-z)/n+z/m))
            assert z == Q(61, 2499)
            assert shifted(Q(1, 2), 1, Q(1, 10), swap) == Q(5726, 28739)
            z4 = Q(7269826579656400, 32949331965921749)
            bound = 1
        assert conditional_shifts(3, *PHASES, z, z4)[bound] == y
        assert conditional_shifts(3, *PHASES, z, 0)[bound] > y > conditional_shifts(3, *PHASES, z, 1)[bound]
        # Reassign bulk and shear to (1,1),(2,2). Both unrestricted
        # endpoint predictions miss the entire fixed-fraction sequential grain class.
        h = 4*(1+z)/3 if name == 'L' else 4/(3*(1-z/2))
        retest = shifted(Q(1, 2), 2, 1, h)
        grain_lo, grain_hi = twofold_assembly_bulk_interval(z)
        if name == 'L':
            assert retest == Q(7013, 4904) and retest-grain_hi == Q(11169, 82671632)
        else:
            assert retest == Q(39740, 28139) and grain_lo-retest == Q(66917, 2838071401)
        # The unique phase covariances bound shear after any positive reassignment.
        _, _, (_, pa, pb) = endpoint(archive[key], rows)
        weights = shear_weights((pa, pb))
        old = sp.Matrix([v for phase in PHASES for v in phase])
        assert min(weights) > 0 and weights.dot(old) == y
        if name == 'L':
            new = sp.Matrix([Q(3, 20), 1, 6, Q(1, 32)])
            retested_upper = weights.dot(new)
            new_lower = conditional_shifts(3, tuple(new[:2]), tuple(new[2:]), z, Q('0.78353'))[0]
            assert new_lower > retested_upper
        else:
            new = sp.Matrix([Q(11, 100), 1, 1, Q(13, 500)])
            retested_lower = y**2/sum(w*a*a/b for w, a, b in zip(weights, old, new))
            new_upper = conditional_shifts(3, tuple(new[:2]), tuple(new[2:]), z, Q('0.21736'))[1]
            assert retested_lower > new_upper
        print(key, 'necessary support dimensions', dimensions, 'independent moment counts', ranks, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checks()
