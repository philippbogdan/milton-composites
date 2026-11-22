"""Split-affine spatial endpoint tests, with exact normal and contrast interpolation."""

from functools import cache
from itertools import combinations_with_replacement
import json
from pathlib import Path

import numpy as np
import sympy as sp

from attainable import IDENTITY, coordinates
from verify_bounds import LOADS, TENSORS
from verify_spatial_branching_wave import HI, LO, N, lower_waves, no_root
from verify_spatial_regular_cells import FORTY, FORTY_DATA, wave_system
from verify_translation_probe_moments import constitutive
from verify_translation_probe_supports import DATA, PHASES, exposing_forms


def integers(matrix):
    return np.array([[int(x) for x in row] for row in matrix.tolist()],dtype=object)


LOAD_BASIS = sp.Matrix.hstack(IDENTITY,*(coordinates(d) for d in LOADS))
CHANGE, INVERSE = integers(LOAD_BASIS), integers(6*LOAD_BASIS.inv())
CARTESIAN = np.array([integers(t) for t in TENSORS])
FRACTION = sp.Symbol('f')
DATA_FILE = Path(__file__).with_name('spatial_branching_quadratics.json')


def tensor_rotation(r):
    rotated = r@CARTESIAN@r.T
    return rotated[:,[0,1,2,0,0,1],[0,1,2,1,2,2]].T


@cache
def normal_grid():
    frames = []
    for s in range(17):
        for t in range(17-s):
            den = 1+s*s+t*t
            # Numerator of the rotation from the quaternion (1,s,t,0).
            r = np.array([[1+s*s-t*t,2*s*t,2*t],
                          [2*s*t,1-s*s+t*t,-2*s],
                          [-2*t,2*s,1-s*s-t*t]],dtype=object)
            assert np.array_equal(r@r.T,den**2*np.eye(3,dtype=int))
            frames.append((r,den))
    return frames


@cache
def rotations():
    return [(np.kron((INVERSE@tensor_rotation(r.T)@CHANGE).T,tensor_rotation(r)),6*den**4)
            for r,den in normal_grid()]


def rotated_amplitudes(waves):
    """Six evaluations polarize a quadratic on a three-dimensional jump space."""
    columns = np.column_stack([waves[:,i] if i==j else waves[:,i]+waves[:,j]
                               for i,j in combinations_with_replacement(range(3),2)])
    a,b,c = columns[:36],columns[36:72],columns[72]
    return (np.hstack([r@a for r,_ in rotations()]),
            np.hstack([r@b for r,_ in rotations()]),
            np.hstack([den*c for _,den in rotations()]))


def quadratic_terms(labels,amplitudes):
    a,b,c = amplitudes
    rows = []
    for i,j in labels:
        if i is None:
            rows.append(-c*b[j])
        elif j is None:
            rows.append(c*a[i])
        else:
            rows.append(a[i]*b[j])
    return np.stack(rows)


def root_derivative(form,waves):
    out = sp.zeros(1,3)
    for i,j,coefficient in form:
        if j is None:
            out += FRACTION*coefficient*waves[i,:]
        elif i is None:
            out += (1-FRACTION)*coefficient*waves[36+j,:]
    return out


def lower_checks():
    raw = json.loads(DATA_FILE.read_text())
    forms = [[(i,j,sp.Poly.from_list(list(reversed(co)),N).as_expr()) for i,j,co in row]
             for row in raw]
    waves = lower_waves()
    degree = max(sp.degree(e,N) for e in waves if e)
    coef_degree = max(sp.degree(v,N) for row in forms for _,_,v in row)
    assert degree == 5 and coef_degree == 7
    # For each normal and each pair, the quadratic is a polynomial of degree at most 17 in n.
    for sample in range(int(2*degree+coef_degree+1)):
        amplitudes = rotated_amplitudes(integers(waves.subs(N,sample)))
        for form in forms:
            matrix = quadratic_terms([(i,j) for i,j,_ in form],amplitudes)
            coefficients = np.array([int(v.subs(N,sample)) for _,_,v in form],dtype=object)
            assert np.all(coefficients@matrix == 0)
    derivatives = [root_derivative(form,waves) for form in forms]
    remaining = []
    for third in derivatives[2:]:
        det = sp.factor(sp.Matrix.vstack(*derivatives[:2],third).det())
        linear = []
        for term,order in sp.factor_list(det)[1]:
            if not term.has(FRACTION):
                no_root(term)
            elif term != FRACTION-1:
                assert order == 1 and sp.degree(term,FRACTION) == 1
                linear.append(term)
        assert len(linear) == 1
        remaining.append(linear[0])
    # The two exceptional roots in f never coincide on the stated n interval.
    no_root(sp.resultant(*remaining,FRACTION))
    print(f'Lower-face split identities and injective root derivative at every 0<f<1, {LO}<=n<={HI}.')


UPPER_SUPPORTS = [
    [(4,None),(10,None),(16,None),(25,None),(1,4),(4,1)],
    [(5,None),(11,None),(17,None),(22,None),(27,None),(0,5),(5,0)],
    [(0,None),(1,None),(6,None),(7,None),(12,None),(13,None),(None,0),(None,1),
     (0,0),(0,1),(3,3),(4,4),(6,1),(7,0),(9,3),(12,0),(12,1),(13,0),(15,3),(16,4)],
]


def upper_wave_columns(phase,parameters):
    name,y,t,v = parameters
    forms,maps,mean = exposing_forms(name,y,t,v,phase)
    system,observed = wave_system(forms,maps,mean,phase,name)
    basis = sp.Matrix.hstack(*system.nullspace())
    assert basis.cols == (observed*basis).rank() == 3
    state = maps[0].row_join(-mean)*basis
    ca,cb = (constitutive(*p) for p in phase)
    a = (ca-cb).inv()*(state[36:,:]-cb*state[:36,:])
    waves = a.col_join(state[:36,:]-a).col_join(basis[36:,:])
    waves *= sp.diag(*[sp.ilcm(*(x.q for x in waves[:,j])) for j in range(3)])
    return waves


def upper_checks(phase,parameters):
    waves = upper_wave_columns(phase,parameters)
    amplitudes = rotated_amplitudes(integers(waves))
    gradients = []
    for labels in UPPER_SUPPORTS:
        values = quadratic_terms(labels,amplitudes)
        # Find coefficients on a subset, then check all 153 normal orientations exactly.
        kernel = sp.Matrix(values[:,:122].T.tolist()).to_DM().nullspace().to_Matrix()
        assert kernel.rows == 1
        coefficients = np.array([int(x) for x in kernel],dtype=object)
        assert np.all(coefficients@values == 0)
        gradients.append(root_derivative([(i,j,v) for (i,j),v in zip(labels,kernel)],waves))
    det = sp.factor(sp.Matrix.vstack(*gradients).det())
    remaining = sp.Poly(sp.cancel(det/FRACTION**2),FRACTION)
    assert remaining.degree() == 1 and remaining.eval(0)*remaining.eval(1) > 0
    print('Upper-face split identities and injective root derivative at every 0<f<1, n =',phase[1][1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    lower_checks()
    upper_checks(FORTY,FORTY_DATA[1][:4])
    upper_checks(PHASES,(DATA[1][0],*DATA[1][2:5]))
