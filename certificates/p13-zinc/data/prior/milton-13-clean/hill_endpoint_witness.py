"""Check polynomial inward witnesses for shear at an exact Hill bulk."""

import itertools
import json
import math
import sys
from fractions import Fraction

import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, PAIRS, TRACE, kelvin, spatial
from opposite_corners import evaluate as outer_bounds
from rank_one_sides import rotate


XYZ = sp.symbols("x y z")
LOADS = [sp.diag(1, -1, 0), sp.diag(1, 1, -2)]
for row, col in PAIRS[3:]:
    value = sp.zeros(3)
    value[row, col] = value[col, row] = 1
    LOADS.append(value)


def rational(v):
    return sp.Rational(Fraction(v))


def tensor_polynomial(terms):
    """Each term has three nonnegative powers and six raw spatial entries."""
    out = sp.zeros(3)
    for a, b, c, data in terms:
        if any(type(i) is not int or i < 0 for i in (a, b, c)) or len(data) != 6:
            raise ValueError("expected three nonnegative powers and six tensor entries per term")
        monomial = XYZ[0]**a*XYZ[1]**b*XYZ[2]**c
        for (i, j), v in zip(PAIRS, data):
            term = rational(v)*monomial
            out[i, j] += term
            if i != j:
                out[j, i] += term
    return out


def spatial_rotation(data):
    if len(data) != 4:
        raise ValueError("an orientation requires four quaternion entries")
    a, b, c, d = map(rational, data)
    norm = a*a+b*b+c*c+d*d
    if norm == 0:
        raise ValueError("zero quaternion")
    v = sp.Matrix([b, c, d])
    skew = sp.Matrix([[0, -d, c], [d, 0, -b], [-c, b, 0]])
    return ((2*a*a-norm)*sp.eye(3)+2*v*v.T+2*a*skew)/norm


def integral(expr):
    return sum(v/math.prod(i+1 for i in p) for p, v in sp.Poly(expr, *XYZ).terms())


def derivative_terms(expr, cell, shape, axes):
    """Distributional derivatives on open cells, faces and edges of the periodic grid."""
    terms = [(tuple((i, -1) for i in cell), expr)]
    for j in set(axes):
        order = axes.count(j)
        next_terms = []
        for key, value in terms:
            derivatives = [value]
            for _ in range(order):
                derivatives.append(shape[j]*sp.diff(derivatives[-1], XYZ[j]))
            if derivatives[-1] != 0:
                next_terms.append((key, derivatives[-1]))
            for delta_order in range(order):
                trace = derivatives[order-1-delta_order]
                for side, sign in ((0, 1), (1, -1)):
                    at_face = sign*trace.subs(XYZ[j], side)
                    if at_face != 0:
                        node = ((cell[j]+side) % shape[j], delta_order)
                        next_terms.append((key[:j]+(node,)+key[j+1:], at_face))
        terms = next_terms
    return terms


def admissible(fields, grid, shape, strain):
    # Saint-Venant compatibility or zero divergence, including periodic interface jumps.
    if strain:
        equations = [[(sp.LeviCivita(i,k,l)*sp.LeviCivita(j,m,n), (l,n), (k,m))
                      for k,l in itertools.permutations(range(3), 2) if i not in (k,l)
                      for m,n in itertools.permutations(range(3), 2) if j not in (m,n)] for i,j in PAIRS]
    else:
        equations = [[(1, (i,j), (j,)) for j in range(3)] for i in range(3)]
    for equation in equations:
        coefficients = {}
        for cell, field in zip(grid, fields):
            for sign, entry, axes in equation:
                if field[entry] == 0:
                    continue
                for key, val in derivative_terms(field[entry], cell, shape, axes):
                    coefficients[key] = coefficients.get(key, 0)+sign*val
        if any(sp.expand(x) != 0 for x in coefficients.values()):
            return False
    return True


def bernstein_controls(tensor):
    coefficients = {}
    for i,j in PAIRS:
        for powers, coefficient in sp.Poly(tensor[i,j], *XYZ).terms():
            matrix = coefficients.setdefault(powers, sp.zeros(3))
            matrix[i,j] = matrix[j,i] = coefficient
    deg = [max(p[k] for p in coefficients) for k in range(3)]
    for index in itertools.product(*(range(m+1) for m in deg)):
        out = sp.zeros(3)
        for p, matrix in coefficients.items():
            if all(x <= y for x,y in zip(p,index)):
                weight = math.prod(sp.Rational(math.comb(y,x),math.comb(z,x)) for x,y,z in zip(p,index,deg))
                out += weight*matrix
        yield out


def nonnegative(value):
    """Order in Q(sqrt(2)), including equality at a hull face."""
    value = sp.expand(value)
    radical = value.coeff(sp.sqrt(2))
    base = value-radical*sp.sqrt(2)
    if not base.is_Rational or not radical.is_Rational:
        raise ArithmeticError("range check expected rational Kelvin data in raw coordinates")
    if radical >= 0:
        return bool(base >= 0 or 2*radical**2 >= base**2)
    return bool(base >= 0 and base**2 >= 2*radical**2)


def positive_semidefinite(matrix):
    """All seven principal minors of a symmetric three-by-three matrix."""
    for size in range(1,4):
        for idx in itertools.combinations(range(3),size):
            if not nonnegative(matrix.extract(idx,idx).det()):
                return False
    return True


def layered_trials(materials, axis, strain):
    rows = [i for i, pair in enumerate(PAIRS) if (axis in pair) == strain]
    wave = sp.eye(6)[:, rows]
    inverses = [(wave.T*m*wave).inv() for m in materials]
    normalizer = sum(inverses, sp.zeros(3)).inv()
    for load in LOADS:
        e = kelvin(load)
        terms = [wave.T*m*e for m in materials]
        common = normalizer*sum((inv*q for inv,q in zip(inverses, terms)), sp.zeros(3,1))
        yield [(load+spatial(wave*inv*(common-q))).applyfunc(sp.expand) for inv,q in zip(inverses,terms)]


def check_witness(c, s, reuss, data):
    shape = tuple(data["grid"])
    if len(shape) != 3 or any(type(i) is not int or i < 1 for i in shape):
        raise ValueError("grid must give three positive integer sizes")
    grid = list(itertools.product(*(range(m) for m in shape)))
    cells = data["cells"]
    if len(cells) != len(grid):
        raise ValueError("expected one cell for every grid point")
    u = rational(data.get("marker_tolerance", 0))
    if not 0 <= u <= sp.Rational(1,4):
        raise ValueError("marker_tolerance must be between 0 and 1/4")
    contraction = (1-u)**16
    fraction = (1-u)**20
    rotations = [spatial_rotation(cell.get("quaternion", [1,0,0,0])) for cell in cells]
    original = spatial(D*(s if reuss else c)*TRACE)
    grains = [(r*original*r.T).applyfunc(sp.expand) for r in rotations]
    fields = [g if cell.get("marker","grain") == "grain" else tensor_polynomial(cell["marker"])
              for g,cell in zip(grains,cells)]
    if any(sp.expand(z.trace()) != 0 for z in fields) or not admissible(fields,grid,shape,reuss):
        raise ValueError("the hydrostatic marker must be traceless and satisfy its periodic wave constraint")

    axes = data.get("support_directions", list(itertools.product((-1,0,1), repeat=3)))
    probes = []
    for axis in axes:
        n = sp.Matrix(list(map(rational, axis)))
        if n.shape != (3,1):
            raise ValueError("a support direction needs three components")
        if n.dot(n):
            probes.append(n.dot(original*n)/n.dot(n))
    if not probes:
        raise ValueError("a nonzero support direction is needed")
    lower, upper = min(probes), max(probes)
    radius2 = sp.trace(original**2)
    retained = []
    for z,g in zip(fields,grains):
        if z == g:
            retained.append(fraction)
            continue
        good = True
        for v in bernstein_controls(z):
            target = contraction*v
            if not (positive_semidefinite(target-lower*sp.eye(3)) and
                    positive_semidefinite(upper*sp.eye(3)-target)):
                raise ValueError("a Bernstein control is outside the certified hydrostatic response hull")
            if not nonnegative(u*u*radius2-sp.trace((v-g)**2)):
                good = False
        retained.append(fraction if good else 0)

    answer = {"certified_good_cells": len(cells)-retained.count(0), "cell_count": len(cells)}
    varying_axes = [i for i,n in enumerate(shape) if n>1]
    for label, test, strain in (("strain", c, True), ("stress", s, False)):
        materials = [rotate(test,r) for r in rotations]
        width = max(sum(abs(x) for x in test.row(i)) for i in range(6))
        opposite = s if strain else c
        width -= 1/max(sum(abs(x) for x in opposite.row(i)) for i in range(6))
        if len(varying_axes)==1 and all(label not in cell for cell in cells):
            trials = layered_trials(materials,varying_axes[0],strain)
        else:
            if any(len(cell.get(label,[[]]*5)) != 5 for cell in cells):
                raise ValueError("each trial list must contain five polynomial fluctuations")
            trials = ([load+tensor_polynomial(cell.get(label,[[]]*5)[i]) for cell in cells]
                      for i,load in enumerate(LOADS))
        energy = 0
        for load, trial in zip(LOADS,trials):
            mean = sum((field.applyfunc(integral) for field in trial), sp.zeros(3))/len(cells)
            if mean != load or not admissible(trial,grid,shape,strain):
                raise ValueError("a shear trial violates its prescribed mean or periodic wave constraint")
            for mat,field,keep in zip(materials,trial,retained):
                x = kelvin(field)
                energy += integral(x.dot(mat*x)+(1-keep)*width*x.dot(x))/sp.trace(load**2)
        energy = sp.factor(energy/(5*len(cells)))
        answer[label+"_energy_upper_bound"] = str(energy)
    return answer


def evaluate(problem):
    c, s = [sp.Matrix(m.tolist()) for m in crystal_matrices(problem)]
    if problem["side"] not in ("voigt","reuss"):
        raise ValueError("side must be voigt or reuss")
    reuss = problem["side"] == "reuss"
    bulk = 1/TRACE.dot(s*TRACE) if reuss else TRACE.dot(c*TRACE)/9
    outer = outer_bounds(dict(stiffness=problem["stiffness"], bulk=bulk))
    lo,hi = map(sp.sympify,outer.get("at_bulk",{}).get("all_physical_shears_between",outer["hill_shear_interval"]))
    witnesses = [check_witness(c,s,reuss,w) for w in problem["witnesses"]]
    if not witnesses:
        raise ValueError("supply at least one witness")
    lower_upper = min(hi, *(sp.sympify(w["strain_energy_upper_bound"])/2 for w in witnesses))
    upper_lower = max(lo, *(1/(2*sp.sympify(w["stress_energy_upper_bound"])) for w in witnesses))
    return {"sharp_bulk": str(bulk), "minimum_shear_enclosure": list(map(str,(lo,lower_upper))),
            "maximum_shear_enclosure": list(map(str,(upper_lower,hi))),
            "included_shear_interval": list(map(str,(lower_upper,upper_lower))) if lower_upper<=upper_lower else [],
            "witnesses": witnesses}


def check_examples():
    c=sp.diag(1,1,2,sp.Rational(1,2),1,2)
    w={"grid":[1,2,1],"cells":[{},{"quaternion":[1,0,1,0]}]}
    result=evaluate({"stiffness":c.tolist(),"side":"voigt","witnesses":[w]})
    row=result["witnesses"][0]
    if sp.sympify(row["strain_energy_upper_bound"]) >= sp.trace(D*c)/5:
        raise ArithmeticError("the exact bulk witness missed its shear improvement")
    if sp.sympify(row["stress_energy_upper_bound"]) >= sp.trace(D*c.inv())/5:
        raise ArithmeticError("the dual shear trial missed its improvement")
    # A different interface breaks the hydrostatic traction condition.
    try:
        check_witness(c,c.inv(),False,dict(w,grid=[2,1,1]))
    except ValueError as error:
        if "wave constraint" not in str(error):
            raise
    else:
        raise ArithmeticError("a forbidden jump passed the hydrostatic test")
    poly = [[0,0,0,["-1/3","-1/3","2/3",0,0,0]],[1,0,0,[0,"1/10000","-1/10000",0,0,0]]]
    thin = check_witness(c,c.inv(),False,{"grid":[1,1,1],"cells":[{"marker":poly}],"marker_tolerance":"1/1000"})
    if thin["certified_good_cells"] != 1:
        raise ArithmeticError("the polynomial repair lost its retained grain fraction")
    grid = list(itertools.product(range(2),range(2),range(1)))
    edge = sp.zeros(3)
    edge[0,1] = edge[1,0] = 1
    if admissible([edge,sp.zeros(3),sp.zeros(3),sp.zeros(3)],grid,(2,2,1),True):
        raise ArithmeticError("the compatibility test missed an edge distribution")
    s = sp.diag(1,2,3,1,1,2)
    s[0,4] = s[4,0] = sp.Rational(1,4)
    s[3,5] = s[5,3] = sp.Rational(1,3)
    dual = evaluate({"stiffness":s.inv().tolist(),"side":"reuss","witnesses":[
        {"grid":[1,1,2],"cells":[{},{"quaternion":[0,0,0,1]}]}]})
    if dual["sharp_bulk"] != "1/6" or dual["maximum_shear_enclosure"][0] != "72/227":
        raise ArithmeticError("the complementary witness missed its exact Reuss bulk")
    return {"voigt":result,"reuss":dual,"polynomial":thin}


if __name__ == "__main__":
    try:
        result = check_examples() if sys.argv[1:] == ["--check-example"] else evaluate(json.load(sys.stdin,parse_float=Fraction))
        print(json.dumps(result,indent=2))
    except (ArithmeticError,KeyError,TypeError,ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
