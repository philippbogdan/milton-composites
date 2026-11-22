"""Equality fields and interface restrictions at the fiftyfold, fortyfold and quartic faces."""

import numpy as np
import sympy as sp

from attainable import IDENTITY, coordinates
from finite_staircase_sections import shifted
from spatial_four_tests import build_test, field_maps, mode_energies, split_coefficients
from spatial_translation_certificate import phase_and_wave
from verify_bounds import LOADS, TENSORS
from verify_interior_contrast_cutoff import CUT, N
from verify_translation_probe_moments import Q, check_positive, constitutive
from verify_translation_probe_supports import (DATA, PHASES, X, exposing_forms,
                                               stabilized_supports)

FORTY = (PHASES[0], (sp.S.One, Q(1, 40)))
FORTY_DATA = (
    ('L', Q(47393687, 1021150120), -Q(966, 240953), Q(9165293333, 1393400357016),
     Q(1590400, 25528753), Q(2811235, 25528753)),
    ('U', Q(922012383, 1352946172), -Q(226912, 33984455), Q(137835924868019, 2771863635952860000),
     Q(32508280, 338236543), -Q(18920069, 1014709629)),
)
PRIME = 1362247


def tensor(v):
    return sum((x*t for x, t in zip(v, TENSORS)), sp.zeros(3))


def phase_relation(basis, a, b):
    for column in range(basis.cols):
        q = tensor(basis[:6, column])
        assert q.trace() == 0
        for j, load in enumerate(LOADS, 1):
            strain = tensor(basis[6*j:6*j+6, column])
            assert strain == a*(q*load+load*q)/2+b*(load*q).trace()*sp.eye(3)
    assert b != 0


def rational_faces():
    fifty_coeffs = ((Q(113011472, 2188389221), Q(207298280, 2188389221)),
                    (Q(35031440, 450305759), -Q(102395728, 6754586385)))
    fifty = [(case[0], *case[2:5], *coeff) for case, coeff in zip(DATA, fifty_coeffs)]
    for phase, cases in ((PHASES, fifty), (FORTY, FORTY_DATA)):
        for name, y, t, v, a, b in cases:
            bases, maps = stabilized_supports(name, y, t, v, phase)
            scalars = sp.diag(field_maps()[1], field_maps()[1])
            assert all((scalars*g*k).is_zero_matrix for g, k in zip(maps[1:], bases[1:]))
            wave = bases[0]
            if name == 'L':
                assert wave[1:3, :].is_zero_matrix
                z = (1-3*X/4)/(1-phase[1][1])
                assert Q(1, 2) < z < Q(3, 4)
                ell = (Q(1, 2)+2*z)/3
                def conductivity(a0, b0):
                    delta = b0-a0
                    return (a0+b0)*Q(1, 2)-delta**2/(12*(a0+delta*ell))
                expected = ((Q(69533,16010), Q(1219,3810), Q(1525,4422)) if phase == PHASES
                            else (Q(1543,355), Q(241,755), Q(305,883)))
                assert tuple(conductivity(*p) for p in ((1,10),(1,0),(0,1))) == expected
            else:
                assert wave.row(18) == wave.row(19) and wave.row(20).is_zero_matrix
                z = (4/(3*X)-1)/(1/phase[1][1]-1)
                assert 0 < z < Q(1, 2)
            k, m = phase[0 if name == 'L' else 1]
            assert (k+m/3)*a+3*k*b != 0
            phase_relation(bases[1 if name == 'L' else 2], a, b)
        print('Both periodic-cell equality tests passed for soft shear', phase[1][1], flush=True)


def residue(value):
    n, d = sp.Rational(value).as_numer_denom()
    return int(n)*pow(int(d), -1, PRIME) % PRIME


def mod_matrix(m):
    out = np.zeros(m.shape, dtype=np.int64)
    for (i, j), v in m.todok().items():
        out[i, j] = residue(v)
    return out


def reduce_rows(matrix):
    """Reduced row echelon form over the stated prime field."""
    a = matrix.copy()
    pivots = []
    for j in range(a.shape[1]):
        i = len(pivots)
        hits = np.flatnonzero(a[i:, j])
        if not hits.size:
            continue
        row = i+hits[0]
        a[[i, row]] = a[[row, i]]
        a[i] = (a[i]*pow(int(a[i, j]), -1, PRIME)) % PRIME
        multipliers = a[:, j].copy()
        multipliers[i] = 0
        a = (a-multipliers[:, None]*a[i]) % PRIME
        pivots.append(j)
    return a, pivots


def rank(a):
    return len(reduce_rows(a)[1])


def one_kernel(a):
    m, pivots = reduce_rows(a)
    free, = set(range(a.shape[1]))-set(pivots)
    out = np.zeros(a.shape[1], dtype=np.int64)
    out[free] = 1
    out[pivots] = -m[:len(pivots), free] % PRIME
    assert np.all((a@out) % PRIME == 0)
    return out


def rotate_columns(R):
    physical = sp.Matrix.hstack(*(coordinates(R*e*R.T) for e in TENSORS))
    basis = sp.Matrix.hstack(IDENTITY, *(coordinates(d) for d in LOADS))
    action = sp.kronecker_product((basis.inv()*physical.inv()*basis).T, physical)
    return sp.diag(action, action)


def tensor_channels(q):
    """The three order-two components of each canonical field, contracted with q."""
    row = q.reshape(9, 1).T
    one_type = sp.Matrix.vstack(*(row*m for m in field_maps()[0]))
    return sp.diag(one_type, one_type)


def degree_two_embedding(q):
    a = coordinates(q).col_join(sp.zeros(30, 1))
    b = sp.zeros(6, 1).col_join(sp.Matrix.vstack(*(coordinates((q*d+d*q)/2) for d in LOADS)))
    c = sp.zeros(6, 1).col_join(sp.Matrix.vstack(*((q*d).trace()*IDENTITY for d in LOADS)))
    return sp.Matrix.hstack(a, b, c)


def wave_system(forms, maps, mean, phases, name):
    """Equality and observation maps on (36 wave coordinates, indicator amplitude)."""
    wave, _, _ = maps
    w, ra, rb = forms
    pair = wave.row_join(-mean)
    e, s = pair[:36, :], pair[36:, :]
    ca, cb = (constitutive(*p) for p in phases)
    a = (ca-cb).inv()*(s-cb*e)
    b = e-a
    system = sp.Matrix.vstack(w.row_join(sp.zeros(36, 1)), ra*a, rb*b)
    observed = sp.eye(37)[36:, :].col_join((a if name == 'L' else b)[:6, :])
    return system, observed


def reconstruction(name, y, t, v, phases):
    """Map the indicator and six entries of the observed hydrostrain to a paired wave."""
    forms, maps, mean = exposing_forms(name, y, t, v, phases)
    system, observed = wave_system(forms, maps, mean, phases, name)
    basis = sp.Matrix.hstack(*system.nullspace())
    data = observed*basis
    assert basis.cols == data.rank() == 3
    fit = basis*(data.T*data).inv()*data.T
    assert fit*data == basis
    return maps[0]*fit[:36, :], mean[:36, :]


def layer_residual(name, y, t, v, phases):
    """Evaluate the geometric functional exactly on parallel half-volume layers."""
    reconstruct, e = reconstruction(name, y, t, v, phases)
    f = Q(1, 2)
    ca, cb = (constitutive(*p) for p in phases)
    target = constitutive(X, y)
    eb = -(cb-ca).inv()*(target+(1-f)*cb+f*ca)*e
    sb = ((1-f)*ca+f*cb)*eb+f*(1-f)*(cb-ca)*e
    k = shifted(f, phases[1][0], phases[0][0], X)
    m = shifted(f, phases[1][1], phases[0][1], y)
    assert sb == constitutive(k, m)*eb
    # All Fourier modes have normal e3. The observed phase hydrostrain equals
    # this tensor times (chi-f), plus a constant ignored at nonzero frequency.
    coefficient = 3*f if name == 'L' else 9*X*(1-f)/(4*phases[1][1])
    shape = coordinates(sp.diag(-1, -1, 2)/3)
    paired = reconstruct*sp.Matrix([1]).col_join(coefficient*shape)
    ew, sw = paired[:36, :], paired[36:, :]
    residuals = [sb+(phase-f)*sw-c*(eb+(phase-f)*ew)
                 for phase, c in ((0,ca), (1,cb))]
    assert sum(r.dot(r) for r in residuals) > 0


def retested_bulk(phases, lower_face, rounded):
    """Joint phase and wave variance bound at the actual moving interior target."""
    y0, t, v = lower_face
    y = Q(1, 21)
    forms, maps, mean = exposing_forms('L', y0, t, v, phases)
    wave = maps[0]
    strains = mean[:36, :]
    difference = strains.col_join(-constitutive(X, y)*strains)
    pair = wave.row_join(-difference)
    e, s = pair[:36, :], pair[36:, :]
    ca, cb = (constitutive(*p) for p in phases)
    phase_a = (ca-cb).inv()*(s-cb*e)
    phase_b = e-phase_a
    energy = (sp.diag(forms[0], 0)+phase_a.T*forms[1]*phase_a
              +phase_b.T*forms[2]*phase_b)

    # Only the axial, reflection-even part contributes to these five scalars.
    rotation = sp.Matrix([[Q(3,5), -Q(4,5), 0], [Q(4,5), Q(3,5), 0], [0,0,1]])
    reflection = sp.diag(1, -1, 1)
    rows = [(rotate_columns(r)-sp.eye(72))*wave for r in (rotation, reflection)]
    basis = sp.diag(sp.Matrix.hstack(*sp.Matrix.vstack(*rows).nullspace()), 1)
    reduced = basis.T*energy*basis
    scalar = field_maps()[1]
    pick = sp.Matrix.vstack(sp.eye(37)[36:, :], scalar*phase_a, scalar*phase_b)*basis
    assert reduced.shape == (7, 7) and pick.rank() == 5
    check_positive(reduced)
    gram = (pick*reduced.inv()*pick.T).inv()
    check_positive(gram)
    penalty = gram[3, 3]-gram[3, 4]**2/gram[4, 4]
    residual = Q(2, 5)*(y-y0)-gram[0, 0]
    assert penalty > 0 and residual > 0
    retest = Q(65, 254)
    trace_a = (retest+X)/(phases[0][0]+X)
    trace_b = (retest+X)/(Q(1, 2)+X)
    lower = retest-(trace_b-trace_a)**2*residual/(36*penalty)
    assert rounded < lower < rounded+Q(1, 10**10)
    print('At soft shear', phases[1][1], 'the retested dilation energy is at least',
          float(lower), 'and at most', retest, flush=True)


def quartic_face():
    """One-sided exact rank transfer to Q[n]/(CUT), using the fortyfold rational face."""
    assert sp.isprime(PRIME) and sp.Poly(CUT, N).is_irreducible
    assert residue(CUT.subs(N, Q(1, 40))) == 0
    name, y, t0, v0, _, _ = FORTY_DATA[0]
    assert residue(y-Q(1, 21)) == 0
    test = build_test('L', *FORTY)
    d, e = test.mean_diagonal(X, Q(1, 21))
    t, v = sp.symbols('t v')
    def chart(m):
        a, b, c, l = split_coefficients(m)
        return a*v+b*t*t+c*t+l
    plane = chart(test.admissible[2][0])
    assert residue(plane.diff(v)) != 0
    cap = -plane.subs(v, 0)/plane.diff(v)
    det = sp.Poly(chart(test.minors(d, e)[2]).subs(v, cap), t)
    assert residue(det.LC()) != 0
    vertex = -det.nth(1)/(2*det.LC())
    assert residue(vertex-t0) == residue(cap.subs(t, vertex)-v0) == 0
    # Check that all parameter-dependent divisions in constructing the
    # active test, its lift, and the phase graph splitting specialize at p.
    ref, allowed = phase_and_wave('L', *FORTY[0])
    _, scalar0, remainder = field_maps()
    hessian = (ref+2*(FORTY[1][1]-1)*remainder).extract(allowed, allowed)
    assert rank(mod_matrix(hessian)) == len(allowed)
    p0 = scalar0[:, allowed]
    scalar_gram = p0*hessian.inv()*p0.T
    assert rank(mod_matrix(scalar_gram)) == 2
    assert all(residue(vv) != 0 for vv in mode_energies('L', FORTY[1])-mode_energies('L', FORTY[0]))
    sB = sp.diag(1/(9*FORTY[1][0]), 2*FORTY[1][1]/5)-test.offset
    assert rank(mod_matrix(sB)) == 2
    point = {v:v0, t:t0}
    slack = chart(test.axial_slack).subs(point)
    assert all(residue(a) != 0 for a in (slack, chart(test.admissible[0][0]).subs(point),
                                          6*slack*d+chart(test.first).subs(point)))
    forms, maps, mean = exposing_forms(name, y, t0, v0, FORTY)
    W, A, B = forms
    J, GA, GB = maps
    system, observed = wave_system(forms, maps, mean, FORTY, name)
    system = mod_matrix(system)
    assert rank(system) == 34 and rank(np.vstack((system, mod_matrix(observed)))) == 37

    # Nonzero Fourier amplitudes must obey this system on the wave and the indicator.
    half_turn = sp.diag(-1, -1, 1)
    quarter_turn = sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    generic = sp.Matrix([[Q(3,5),-Q(4,5),0],[Q(4,5),Q(3,5),0],[0,0,1]])
    reflect = sp.diag(1,-1,1)
    def character(rotation, sign):
        m = (rotate_columns(rotation)-sign*sp.eye(72))*J
        return mod_matrix(m.row_join(sp.zeros(72, 1)))
    zero_scalar = np.eye(1, 37, 36, dtype=np.int64)
    assert rank(np.vstack((system, character(half_turn,-1), zero_scalar))) == 37
    c0 = one_kernel(np.vstack((system, character(generic,1), character(reflect,1))))
    c2 = one_kernel(np.vstack((system, character(quarter_turn,-1), character(reflect,1), zero_scalar)))

    # No scalar phase fluctuation survives, and all A fluctuations are order two.
    scalar = sp.diag(IDENTITY, sp.Matrix.vstack(*(coordinates(d) for d in LOADS)))
    assert all(rank(mod_matrix(m*scalar)) == 2 for m in (A, B))
    assert rank(mod_matrix(sp.Matrix.vstack(A, *field_maps()[0]))) == 36

    axial = sp.diag(-1,-1,2)
    plane = sp.diag(1,-1,0)
    c0 = (mod_matrix(tensor_channels(axial)*J)@c0[:36]) % PRIME
    c2 = (mod_matrix(tensor_channels(plane)*J)@c2[:36]) % PRIME
    u = degree_two_embedding(axial)
    columns = np.column_stack((c0,c2))
    assert rank(columns) == 2
    top = np.hstack((mod_matrix(A*u), np.zeros((36,2), dtype=np.int64)))
    bottom = np.hstack((mod_matrix(tensor_channels(axial)*GA*u), -columns))
    test = np.vstack((top,bottom))
    # Any nonzero surviving copy has a hydrostatic-load deviator and a
    # nonzero spherical coefficient after subtracting sym(D Q).
    assert rank(np.vstack((test, np.eye(1,5,0, dtype=np.int64)))) == 5
    assert rank(np.vstack((test, np.eye(1,5,2, dtype=np.int64)))) == 5
    k, m = FORTY[0]
    equilibrium = mod_matrix(sp.Matrix([[0, k+m/3, 3*k, 0, 0]]))
    assert rank(np.vstack((test, equilibrium))) == 5
    z = (1-3*X/4)/(1-N)
    assert Q(1,2) < z.subs(N,Q('.025750')) < z.subs(N,Q('.025752')) < Q(3,4)
    print('The same lower-face rigidity holds at the exact quartic contrast cutoff.', flush=True)


def conductivity_at_fixed_bulk():
    k,l,m,n,f,x,L = sp.symbols('k l m n f x L')
    var = f*(1-f)
    e = -(x+(1-f)*l+f*k)/(l-k)
    bulk = shifted(f,l,k,x)
    limit = (1-f+2*(3*x/4-m)/(n-m))/3
    bulk_energy = 9*((1-f)*k*(e-f)**2 + f*l*(e+1-f)**2)
    shear_energy = 18*var*(2*m/3+(n-m)*(L-(1-f)/3))
    assert sp.factor(bulk_energy+shear_energy-9*bulk*e**2-18*var*(n-m)*(L-limit))==0
    assert sp.factor(6*(n-m)*limit-3*x-2*((1-f)*n+f*m)+6*m)==0
    for contrast,expected in ((40,Q(1543,355)),(50,Q(69533,16010))):
        vals = {k:Q(1,10),l:1,m:1,n:Q(1,contrast),f:Q(1,2),x:Q(17,28)}
        assert (1+9*f-27*var/(1+9*limit)).subs(vals)==expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    conductivity_at_fixed_bulk()
    rational_faces()
    quartic_face()
    for phase, face in ((PHASES, [(r[0], *r[2:5]) for r in DATA]),
                        (FORTY, [r[:4] for r in FORTY_DATA])):
        for parameters in face:
            layer_residual(*parameters, phase)
    retested_bulk(PHASES, DATA[0][2:5], Q('.2472536024'))
    retested_bulk(FORTY, FORTY_DATA[0][1:4], Q('.2549785876'))
