"""Find positive rational joint moments at a specified crystal, bulk and shear."""

import argparse
import gzip
import json
import time
from fractions import Fraction as F
from pathlib import Path

import cvxpy as cp
import numpy as np

from check_quadratic import add_positive_bases, verify
from inner import ROOT, constants
from sdp import crystal, joint


def solve(point):
    c = constants(point["crystal"])
    scale = 100
    kp,_ = crystal.raw_energy(crystal.hex_voigt(*(x/scale for x in c)))
    a,b = 3*F(point["K"])/scale,2*F(point["mu"])/scale
    m = cp.Variable((36,36),symmetric=True)
    n = cp.Variable((36,36),symmetric=True)
    margin = cp.Variable()
    constraints = [m >> margin*np.eye(36),n >> margin*np.eye(36),margin<=1]
    for h,w,z in joint.constraint_data(kp,a,b):
        constraints.append(cp.trace(h@m)-cp.trace(w@n)==z)
    problem = cp.Problem(cp.Maximize(margin),constraints)
    problem.solve(solver=cp.CLARABEL,tol_gap_abs=1e-13,tol_gap_rel=1e-13,tol_feas=1e-13,max_iter=500)
    if m.value is None or n.value is None:
        raise ValueError("the numerical solve produced no candidate moment matrices")
    m,n,_,_ = joint.repair(kp,a,b,m.value,n.value)
    data = dict(point,scale=str(scale),M=[[str(v) for v in r] for r in m],
                N=[[str(v) for v in r] for r in n])
    add_positive_bases(data)
    verify(data)
    return data


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--points",type=Path,default=ROOT/"certificates/quadratic/points.json")
    p.add_argument("--cases",nargs="+",help="names in the point specification")
    p.add_argument("--output-dir",type=Path,required=True)
    args = p.parse_args()
    points = json.loads(args.points.read_text())
    args.output_dir.mkdir(parents=True,exist_ok=True)
    for name in args.cases or points:
        start = time.perf_counter()
        data = solve(points[name])
        payload = json.dumps(data,separators=(",",":")).encode()
        (args.output_dir/(name+".json.gz")).write_bytes(gzip.compress(payload,mtime=0))
        print(f"{name} at K={data['K']} and shear={data['mu']} verified, {time.perf_counter()-start:.3f} s",
              flush=True)
