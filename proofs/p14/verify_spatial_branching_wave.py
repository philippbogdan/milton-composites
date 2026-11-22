"""Exact wave equations on the two active spatial translation faces at the probe bulk."""

from functools import cache

import sympy as sp

from attainable import coordinates
from spatial_four_tests import field_maps, split_coefficients
from spatial_translation_certificate import phase_and_wave
from verify_bounds import LOADS
from verify_interior_contrast_cutoff import A, B, N, X, lower_shift, symbolic_test
from verify_translation_contrast_branch import direction
from verify_translation_probe_moments import constitutive


LO, HI = sp.Rational(1, 50), sp.Rational(13, 500)


@cache
def factor(value):
    return sp.factor(value)


def no_root(polynomial):
    poly = sp.Poly(polynomial, N)
    assert poly and poly.count_roots(LO, HI) == 0


def lower_waves():
    """Phase deviations a,b and indicator c in order (transverse, transverse, axial)."""
    n = N
    denominator = 5017600*n**4+1172864*n**3-4697952*n**2-1102173*n-46116
    gamma = 1120*n*(4480*n**3-952*n**2-1755*n-126)/denominator
    eta = 560*n*(1548*n**2-2095*n-551)/denominator
    for coefficient in (eta,(A[0]+A[1]/3)*gamma+3*A[0]*eta):
        no_root(sp.fraction(factor(coefficient))[0])
    az = (3*X-4*n)/(2*(1-n))
    transverse = sp.Matrix([[0,1,0],[1,0,0],[0,0,0]])
    modes = [(sp.diag(1,-1,0),0), (transverse,0), (az*sp.diag(-1,-1,2)/2,1)]
    columns = []
    for q, c in modes:
        aa, bb = [q], [c*sp.diag(-1,-1,2)-q]
        for load in LOADS:
            a = gamma*(q*load+load*q)/2+eta*(load*q).trace()*sp.eye(3)
            lame_jump = A[0]-B[0]-2*(1-n)/3
            rhs = c*2*(n+lower_shift(n))*load-2*(1-n)*a-lame_jump*a.trace()*sp.eye(3)
            total = sp.zeros(3)
            total[2,2] = rhs[2,2]/(1+4*n/3)
            for i in (0,1):
                total[i,2] = total[2,i] = rhs[i,2]/(2*n)
            aa.append(a)
            bb.append(total-a-c*load)
        col = sp.Matrix.vstack(*(coordinates(e) for e in aa+bb),sp.Matrix([c])).applyfunc(factor)
        den = sp.lcm([sp.denom(e) for e in col])
        no_root(den)
        col = col.applyfunc(lambda e: sp.cancel(e*den))
        unit = sp.ilcm(*(v.q for e in col for v in sp.Poly(e,N).all_coeffs()))
        columns.append((unit*col).applyfunc(sp.expand))
    return sp.Matrix.hstack(*columns)


def face_forms(name):
    """The active translation in the same paired canonical coordinates on either face."""
    test = symbolic_test(name)
    y, t, square = direction(name)
    def value(m):
        a, b, c, d = split_coefficients(m)
        return factor(a*square+b*t*t+c*t+d)

    lower = name == 'L'
    hydro = factor(test.offset[0,0]+(1/(9*X) if lower else X))
    ref, other = (A,B) if lower else (B,A)
    reference, indices = phase_and_wave(name,*ref)
    opposite, _ = phase_and_wave(name,*other)
    maps, scalar, remainder = field_maps()
    correction = 2*(N-1) if lower else (1-1/N)/2
    base = reference+correction*remainder
    inverse = base.extract(indices,indices).inv().applyfunc(factor)
    sc = scalar[:,indices]
    penalty = (sc*inverse*sc.T).inv().applyfunc(factor)
    lift = (inverse*sc.T*penalty).applyfunc(factor)
    axial = sp.diag(-1,-1,2).reshape(9,1)
    first = factor((axial.T*maps[0][:,indices]*lift)[0,0])
    last = factor((axial.T*(t*maps[1]+maps[2])[:,indices]*lift)[0,1])
    slack = value(test.axial_slack)
    tau = value(test.admissible[0][0])
    ratio = factor(first*last/(6*slack*hydro+first**2*square))
    h, g = (ratio/(9*X),sp.Rational(1,5)) if lower else (-ratio/3,-1/(10*y))

    def scale(m):
        return sp.diag(square*h*h*m[:6,:6],g*g*m[6:,6:])

    normal = sp.Matrix([square*h*first,g*last])
    penalty = (sp.diag(square*h*h*penalty[0,0],g*g*penalty[1,1])
               -normal*normal.T/(6*slack)).applyfunc(factor)
    tensor = square*h*maps[0]+g*(t*maps[1]+maps[2])
    translation = (scale(base)-tensor.T*tensor/tau-scalar.T*penalty*scalar).applyfunc(factor)
    phase_forms = []
    for phase, energy in zip((A,B),(reference,opposite) if lower else (opposite,reference)):
        stiffness = constitutive(*phase)
        select = (sp.diag(stiffness[:6,:6],sp.eye(30)) if lower else
                  sp.diag(sp.eye(6),stiffness[6:,6:]))
        phase_forms.append((select.T*(scale(energy)-translation)*select).applyfunc(factor))
    left, right = sp.diag(sp.zeros(6),sp.eye(30)), sp.diag(sp.eye(6),sp.zeros(30))
    select = left.row_join(right) if lower else right.row_join(left)
    coords = [6*j+i for j in range(6) for i in (2,4,5)]
    coords += [36+6*j+i for j in range(6) for i in (0,1,3)]
    embedding = sp.eye(72)[:,coords]
    mixed = select*embedding
    return [(mixed.T*translation*mixed).applyfunc(factor),*phase_forms], embedding


def face_system(name):
    forms, embedding = face_forms(name)
    loads = sp.Matrix.vstack(coordinates(sp.eye(3)),*(coordinates(d) for d in LOADS))
    difference = loads.col_join(-constitutive(X,direction(name)[0])*loads)
    total = embedding.row_join(-difference)
    ca, cb = constitutive(*A), constitutive(*B)
    a = ((ca-cb).inv()*(total[36:,:]-cb*total[:36,:])).applyfunc(factor)
    b = total[:36,:]-a
    system = sp.Matrix.vstack(forms[0].row_join(sp.zeros(36,1)),forms[1]*a,forms[2]*b)
    return system.applyfunc(factor), embedding, difference


def rank_on_interval(system, check_nonzero=no_root):
    at_forty = system.subs(N,sp.Rational(1,40))
    columns = at_forty.to_DM().rref()[1]
    rows = at_forty[:,list(columns)].T.to_DM().rref()[1]
    assert len(rows) == len(columns) == 34
    selected = system.extract(rows,columns)
    # The reflection characters at the fixed normal divide this minor into small blocks.
    remaining = set(range(34))
    factors = set()
    while remaining:
        row_set, col_set = {min(remaining)}, set()
        while True:
            cols = {j for i in row_set for j in range(34) if selected[i,j] != 0}
            rows = {i for j in cols for i in range(34) if selected[i,j] != 0}
            if rows == row_set and cols == col_set:
                break
            row_set, col_set = rows, cols
        remaining -= row_set
        assert len(col_set) == len(row_set)
        block = selected.extract(sorted(row_set),sorted(col_set))
        polynomial_rows = []
        for row in block.tolist():
            den = sp.lcm([sp.denom(e) for e in row])
            check_nonzero(den)
            polynomial_rows.append([sp.cancel(den*e) for e in row])
        polynomial_matrix = sp.Matrix(polynomial_rows).to_DM()
        determinant = polynomial_matrix.domain.to_sympy(polynomial_matrix.det())
        assert determinant
        factors.update(p for p,_ in sp.factor_list(determinant)[1])
    for p in factors:
        check_nonzero(p)


def check_waves():
    waves = lower_waves()
    system, embedding, difference = face_system('L')
    ca, cb = constitutive(*A), constitutive(*B)
    a,b,c = waves[:36,:], waves[36:72,:], waves[72,:]
    total = (a+b).col_join(ca*a+cb*b)+difference*c
    coords = embedding.T*total
    assert (embedding*coords-total).applyfunc(factor).is_zero_matrix
    assert (system*coords.col_join(c)).applyfunc(factor).is_zero_matrix
    rank_on_interval(system)
    print('The three specified wave columns span the lower-face kernel on [1/50,13/500].')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check_waves()
