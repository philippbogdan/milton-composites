"""Exact primal checks on the best possible second-moment exclusions at the zinc slice."""

import argparse
import gzip
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from inner import BASIS, METRIC, ROOT, ZINC, constants, grain, hill_bulks
from energy_bounds import integer_matrix, inverse, positive_integer
from replay import replay


def pairings(indices):
    """Enumerate the 7*5*3*1 Cartesian pairings of eight tensor indices."""
    if not indices:
        yield ()
        return
    a, *rest = indices
    for i, b in enumerate(rest):
        for pairs in pairings(rest[:i]+rest[i+1:]):
            yield ((a,b),)+pairs


def load_basis():
    e = BASIS.astype(np.int64)
    return np.array([np.eye(3,dtype=np.int64),e[0]-e[2],e[1]-e[2],*e[3:]])


def contraction_grams():
    loads = load_basis()
    gram = np.einsum("aij,bij->ab",loads,loads)
    dual, _ = integer_matrix(inverse(gram)@loads.reshape(6,9))
    # A common positive scaling of all dual basis tensors cancels in the
    # homogeneous tests. Six is one possible denominator of this basis.
    basis = np.einsum("pij,akl->paijkl",BASIS.astype(np.int64),
                      dual.astype(np.int64).reshape(6,3,3)).reshape(36,3,3,3,3)
    for pairs in pairings(list(range(8))):
        word = [""]*8
        for letter,(a,b) in zip("ijkl",pairs):
            word[a] = word[b] = letter
        yield np.einsum("p"+"".join(word[:4])+",q"+"".join(word[4:])+"->pq",basis,basis)


def diagonal_proof(matrix, basis):
    if len(basis)!=36 or any(len(r)!=36 or any(type(v) is not int for v in r) for r in basis):
        return False
    b = np.array(basis,dtype=object)
    h = b.T@matrix@b
    return all(2*h[i,i]>sum(abs(v) for v in h[i]) for i in range(36))


def add_positive_bases(data):
    """Find integer congruences; each proposed diagonal-dominance proof is checked exactly."""
    for key in ("M","N"):
        mat = np.array([[F(v) for v in row] for row in data[key]],dtype=object)
        matrix,_ = integer_matrix(mat)
        try:
            chol = np.linalg.cholesky(mat.astype(float))
            whiten = np.linalg.solve(chol.T,np.eye(36))
            for grid in (2**20,2**36,2**50):
                b = [[round(float(v)*grid) for v in r] for r in whiten]
                if diagonal_proof(matrix,b):
                    data["basis_"+key] = b
                    break
        except (ValueError,OverflowError,np.linalg.LinAlgError):
            pass
    return data


def positive_moment(data,basis=None):
    if len(data)!=36 or any(len(r)!=36 for r in data):
        raise ValueError("an exact moment matrix must be 36 by 36")
    mat = np.array([[F(v) for v in row] for row in data],dtype=object)
    n, den = integer_matrix(mat)
    if not np.array_equal(n,n.T):
        raise ValueError("the rational moment matrix is asymmetric")
    if not (diagonal_proof(n,basis) if basis is not None else positive_integer(n)):
        raise ValueError("the supplied rational moment is not symmetric positive definite")
    return n, den


def verify(data):
    c = constants(data["crystal"])
    k, mu, scale = map(F,(data["K"],data["mu"],data["scale"]))
    kr,kv = hill_bulks(c)
    if not kr<=k<=kv or scale<=0 or mu<=0:
        raise ValueError("expected a positive affine scaling, shear and admissible exact bulk")
    m, dm = positive_moment(data["M"],data.get("basis_M"))
    n, dn = positive_moment(data["N"],data.get("basis_N"))
    ident = np.eye(36,dtype=np.int64).astype(object)
    # Raw physical stress under strain x is W^{-1} K_raw x, also for each
    # of the six independent columns of a load map.
    constitutive = inverse(METRIC)@grain(c,[0,0,1])*F(1,scale)
    g, dg = integer_matrix(np.vstack([ident,np.kron(constitutive,np.eye(6,dtype=int))]))
    loads = load_basis()
    pairs = ((0,0),(1,1),(2,2),(1,2),(0,2),(0,1))
    x = np.array([[int(l[i,j]) for l in loads] for i,j in pairs],dtype=object)
    y = x*np.array([3*k/scale]+[2*mu/scale]*5,dtype=object)
    z, dz = integer_matrix(np.r_[x.ravel(),y.ravel()][None,:])

    div = math.lcm(dm*dg*dg,dn,dz*dz)
    residual = (div//(dm*dg*dg))*(g@m@g.T)-(div//(dz*dz))*np.outer(z,z)
    # With wave normal e3, strains have rows 33,23,13 and stresses 11,22,12.
    wave = [6*p+a for p in (2,3,4) for a in range(6)]
    wave += [36+6*p+a for p in (0,1,5) for a in range(6)]
    residual[np.ix_(wave,wave)] -= (div//dn)*n
    blocks = (residual[:36,:36],residual[36:,36:],residual[:36,36:])
    count = 0
    for gram in contraction_grams():
        for block in blocks:
            if np.sum(gram*block)!=0:
                raise ValueError("joint strain/stress moment identity failed")
            count += 1
    if count!=315:
        raise ArithmeticError("incomplete enumeration of Cartesian contractions")
    return mu


def check():
    actual = replay(json.loads((ROOT/"certificates/zinc66.json").read_text()))
    values = []
    for side in ("min","max"):
        path = ROOT/"certificates/quadratic"/(side+".json.gz")
        with gzip.open(path,"rt") as stream:
            data = json.load(stream)
        if constants(data["crystal"])!=ZINC or F(data["K"])!=66:
            raise ValueError("the nominal limit certificate does not match the measured slice")
        values.append(verify(data))
    low, high = F(actual["minimum"][0]),F(actual["maximum"][1])
    if not low<=values[0]<=values[1]<=high:
        raise ArithmeticError("inconsistent primal and exclusion certificates")
    def exact_decimal(x):
        # All the displayed endpoint rationals terminate within this grid.
        scaled = x*10**8
        if scaled.denominator!=1:
            return str(x)
        a,b = divmod(int(scaled),10**8)
        return f"{a}.{b:08d}"
    return {"bulk_GPa":"66", "pairings_per_block":105, "blocks":["strain","stress","strain_stress"],
            "positive_definite_matrices_per_datum":2,
            "best_quadratic_lower_exclusion_GPa":list(map(exact_decimal,(low,values[0]))),
            "best_quadratic_upper_exclusion_GPa":list(map(exact_decimal,(values[1],high))),
            "remaining_exclusion_improvement_at_most_GPa":
                list(map(exact_decimal,(values[0]-low,high-values[1])))}


def measurement_check(template_path):
    from evaluate import decimal
    from exclusions import compile_bounds
    from measurements import read_problem, slices, stiffness_axes
    box,band = read_problem(json.loads((ROOT/"examples/zinc_box.json").read_text()))
    outer = compile_bounds(box,template_path)
    cells = itertools.product(*stiffness_axes(box,(1,2,2,1,1)))
    cell_bounds = [compile_bounds(c,template_path) for c in cells]
    rows = []
    for sub in slices(band,8):
        a,b = outer(sub)
        pieces = [fn(sub) for fn in cell_bounds]
        rows.append((max(a,min(l for l,_ in pieces)),min(b,max(h for _,h in pieces))))
    lower,upper = min(r[0] for r in rows),max(r[1] for r in rows)
    witnesses = []
    values = []
    for side in ("min","max"):
        with gzip.open(ROOT/"certificates/quadratic"/("box_"+side+".json.gz"),"rt") as stream:
            data = json.load(stream)
        c,k = constants(data["crystal"]),F(data["K"])
        if not (all(a<=v<=b for v,(a,b) in zip(c,box)) and band[0]<=k<=band[1]):
            raise ValueError("a proposed moment datum lies outside the measurement set")
        values.append(verify(data))
        witnesses.append({key:data[key] for key in ("crystal","K","mu")})
    if not lower<=values[0]<=values[1]<=upper:
        raise ArithmeticError("inconsistent uniform quadratic certificates")
    return {"measurement_input":"examples/zinc_box.json","pairings_per_block":105,
            "best_uniform_quadratic_lower_exclusion_GPa":[decimal(lower,8),decimal(values[0],8,True)],
            "best_uniform_quadratic_upper_exclusion_GPa":[decimal(values[1],8),decimal(upper,8,True)],
            "remaining_exclusion_improvement_at_most_GPa":[decimal(values[0]-lower,8,True),
                                                          decimal(upper-values[1],8,True)],
            "admissible_primal_witnesses":witnesses}


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--measurement-box",action="store_true",help="check limits on the whole zinc measurement set")
    p.add_argument("--translations",type=Path,default=ROOT/"certificates/translations_deep.json")
    args = p.parse_args()
    values = measurement_check(args.translations) if args.measurement_box else check()
    result = json.dumps(values,indent=2)+"\n"
    if args.output:
        args.output.write_text(result)
    print(result,end="")
