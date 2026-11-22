"""Rational seed bounds actually used by the weighted half-volume C15 witness."""
import importlib.util
import subprocess,tempfile
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from finite_staircase_sections import log_lower
from verify_planar_coated_edge import PROFILES,coated_core_moment
from verify_aligned_honeycomb_edge import aligned_edge
from square_edge_laminate import angular_pair,stopped_edge_pair

ROOT=Path(__file__).resolve().parents[2]
def check():
    grid_dir=ROOT/'certificates/baseline/p14planar'
    spec=importlib.util.spec_from_file_location('planar_grid',grid_dir/'check.py')
    checks=importlib.util.module_from_spec(spec);spec.loader.exec_module(checks)
    with np.load(Path(__file__).with_name('planar_coated_fraction_cells.npz'),allow_pickle=False) as z:
        coeff=z['f3']
    assert coeff.shape==(2,113,199) and not coeff[:,56,99].any()
    assert np.array_equal(coeff[0],coeff[0,::-1,::-1]) and np.array_equal(coeff[1],-coeff[1,::-1,::-1])
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);exe=d/'grid';inp=d/'input'
        subprocess.run(['c++','-std=c++17','-O3',str(grid_dir/'grid.cpp'),'-o',str(exe)],check=True)
        with inp.open('w') as out:
            print(3,56,99,978610,781940,999410,872900,file=out)
            for x,y in checks.roots():print(x,y,file=out)
            for i,j in np.ndindex(coeff.shape[1:]):print(int(coeff[0,i,j]),int(coeff[1,i,j]),file=out)
        with inp.open('rb') as data:subprocess.run([str(exe)],stdin=data,check=True)
    z=aligned_edge(Q(1,3),Q(1,15),48);assert z>Q('.973')
    print('Honeycomb at one third exceeds 0.973.',flush=True)
    # For every stopping fraction the archived maximum is met by one of
    # the two explicitly verified recipes, including when the density rises.
    a,Z,B,C,D=PROFILES[1];assert (a,Z,B,C,D)==tuple(map(Q,['.3','.97861','.78194','.99941','.87290']))
    for g in [Q(i,48) for i in range(1,16)]+[Q(3,10)]:
        c=g/a if g<=a else (1-g)/(1-a)
        transfer=(c*c*(1-a)*Z+2*c*(1-c)*B+(1-c)**2*C)/(1-g) if g<=a else c*c*((1-c)*D+c*a*(1-a)*Z)/(g*(1-g))
        staircase=(1-g)*(2*log_lower(1/(1-g))-g)/g
        assert max(staircase,transfer)==max(staircase,coated_core_moment(g)/(1-g))
        seed=Q(int(max(staircase,transfer)*10**8),10**8)
        z,m=stopped_edge_pair(Q(1,3),g,seed)
        assert z>=0 and (1-Q(1,3))*z>=((1-Q(1,3))*m)**2
    print('All sixteen stopping recipes use the staircase or the verified 3/10 Fourier seed.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    check()
