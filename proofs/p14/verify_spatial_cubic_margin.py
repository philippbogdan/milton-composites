"""A conservative rational shear exclusion strictly inside the all-loading comparison."""

import json
from fractions import Fraction as F
from pathlib import Path

import sympy as sp

from attainable import GRAM, coordinates
from finite_staircase_sections import attainable_interval, cubic_axis_shear, shear_shift, shifted
from spatial_nested_coatings import UPPER_PROBE_SHEARS, mix_boxes
from verify_bounds import LOADS
from verify_fiftyfold_tree import tree_box
from verify_interior_contrast_cutoff import lower_shift
from verify_spatial_cubic_exclusion import ARCHIVE
from verify_spatial_regular_cells import FORTY, FORTY_DATA, wave_system
from verify_translation_probe_moments import constitutive
from verify_translation_probe_supports import DATA, PHASES, exposing_forms


def entry_sum(matrix):
    return sum(abs(v) for v in matrix)


def check_upper_probe_trees():
    recipes = json.loads(Path(__file__).with_name('spatial_upper_probe_trees.json').read_text())
    k, half = F(3,8), F(1,2)
    for contrast, shares in [(40,(1433818,1433812)),(50,(8699078,8699083))]:
        n = F(1,contrast)
        left,right = (tree_box(recipes[str(contrast)],n,(12,w)) for w in shares)
        assert left[1] < k < right[0]
        floor = max(mix_boxes(k,left,right,True),mix_boxes(k,right,left,True))
        assert UPPER_PROBE_SHEARS[n] <= floor < UPPER_PROBE_SHEARS[n]+F(1,10**10)
        for a,b in [((F(1,10),1),(1,n)),((1,n),(F(1,10),1))]:
            lo,hi = attainable_interval(3,a,b,half,k,certified_cells=True)
            assert lo < UPPER_PROBE_SHEARS[n] <= hi
        print(f'At bulk 3/8 the {contrast}-fold tree attains at least {float(floor):.10f}.')


def check(phase,parameters,attained):
    name,y,t,v = parameters
    n = phase[1][1]
    forms,maps,mean = exposing_forms(*parameters,phase)
    system,_ = wave_system(forms,maps,mean,phase,name)
    basis = sp.Matrix.hstack(*system.nullspace())
    cols = system.to_DM().rref()[1]
    rows = system[:,list(cols)].T.to_DM().rref()[1]
    inverse_size = entry_sum(system.extract(rows,cols).inv())
    ca,cb = (constitutive(*p) for p in phase)
    total = maps[0].row_join(-mean)
    a = (ca-cb).inv()*(total[36:,:]-cb*total[:36,:])
    state = sp.eye(37)[36:,:].col_join(a).col_join(total[:36,:]-a)
    wave = state*basis
    b_h = wave[37:43,:]
    assert list(wave[0,:2]) == [0,0] and wave[0,2] != 0
    left = wave[:,:2]*(b_h[:,:2].T*GRAM*b_h[:,:2]).inv()*b_h[:,:2].T*GRAM
    fit = ((wave[:,2]-left*b_h[:,2])/wave[0,2]).row_join(left)
    shear_loads = sp.zeros(6,1).col_join(sp.Matrix.vstack(*(coordinates(d) for d in LOADS)))
    ta = (ca-cb).inv()*cb*shear_loads
    tb = shear_loads+ta
    _,ra,rb = forms
    penalty = 1+max(entry_sum(m) for m in forms)+entry_sum(ra*ta)+entry_sum(rb*tb)
    error = 1+3*(entry_sum(state)*inverse_size*penalty+entry_sum(ta)+entry_sum(tb))
    operator = 1+6*entry_sum(fit)
    leakage = (1+1003*operator)*error
    moment = 1+73*7*2100*40000000*operator

    data = json.loads(ARCHIVE.read_text())[str(1/n)]
    gradients = {j:sum(abs(v) for row in g for _,v in row) for j,g in data['gradients'].items()}
    quadratics = {j:sum(abs(v) for i,k,v in q) for j,q in data['quadratics'].items()}
    lipschitz = 0
    for weight,term in data['terms']:
        if term[0] == 'l':
            coeff = 3
        elif term[0] == 'q':
            coeff = 18*quadratics[str(term[1])]
        else:
            coeff = 81*sp.prod(gradients[str(i)] for i in term[1:])
        lipschitz += abs(weight)*coeff
    lipschitz *= sp.Rational(24,abs(data['mean_factor']))
    bound = lipschitz*(1+moment**2)*leakage
    assert bound < 2*10**58
    half = sp.Rational(1,2)
    exponent = sp.Rational(1,10**118)
    probe_shift = 1/(1/y+exponent)
    physical_cap = 1/(1/y+(half*(1-half))**2/(4*10**116))
    assert lower_shift(n) < physical_cap < probe_shift < y < 1
    cap,probe,ceiling = (shifted(half,n,1,s) for s in (physical_cap,probe_shift,y))
    assert 0 < ceiling-probe < ceiling-cap < sp.Rational(1,10**117)
    inner = attainable_interval(3,phase[0],phase[1],half,sp.Rational(3,8))[1]
    assert inner >= attained and inner < cap
    h = sp.Rational(610,11583) if n == sp.Rational(1,40) else sp.Rational(5795,116424)
    core_share = half/(1-h)
    k,m = phase[0]
    fine_bulk = shifted(h,k,1,4*n/3)
    fine_shear = cubic_axis_shear(phase[1],phase[0],h)
    assert shifted(core_share,fine_bulk,k,4*m/3) == sp.Rational(3,8)
    assert shifted(core_share,fine_shear,m,shear_shift(3,k,m)) == inner
    print(f'n={n}: certified shear improvement {float(ceiling-cap):.8g}; '
          f'excluded interior point {float(ceiling-probe):.8g} below the comparison.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check_upper_probe_trees()
    check(FORTY,FORTY_DATA[1][:4],sp.Rational('0.30910172'))
    check(PHASES,(DATA[1][0],*DATA[1][2:5]),sp.Rational('0.30446746'))
