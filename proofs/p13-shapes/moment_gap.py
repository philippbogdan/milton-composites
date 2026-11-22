"""Check a rational pair that passes every quadratic test and violates the cubic shear bound."""

import itertools
import json
import math
import sys
from fractions import Fraction as F

import numpy as np

from energy_bounds import RAW, crystal_matrices, integer_matrix, inverse


def raw_map(images):
    return np.array([m[[0,1,2,1,2,0],[0,1,2,2,0,1]] for m in images], dtype=object).T


def sphere_cubature():
    """Exact sphere integral for polynomials of total degree at most nine."""
    axes = [(1,0,0),(F(3,5),F(4,5),0),(F(1,3),F(2,3),F(2,3)),
            (F(2,7),F(3,7),F(6,7))]
    rows = []
    for x,y,z in axes:
        a,b,c = x*x,y*y,z*z
        e2 = a*b+b*c+c*a
        rows.append([1,e2,a*b*c,e2*e2])
    # Spherical even monomials have mean prod_i (2*j_i-1)!! / (2*sum(j_i)+1)!!.
    mean = np.array([1,F(1,5),F(1,105),F(1,21)],dtype=object)
    weights = inverse(np.array(rows,dtype=object).T)@mean
    for axis,weight in zip(axes,weights):
        orbit = {tuple(s*v for s,v in zip(signs,p)) for p in itertools.permutations(axis)
                 for signs in itertools.product((-1,1),repeat=3)}
        for n in orbit:
            yield n,weight/len(orbit)


def paired(x,y):
    return np.concatenate((x.ravel(),y.ravel()))


def check_wave(vector, normal):
    """Test the actual paired strain and stress load columns in raw coordinates."""
    proj = np.outer(normal,normal)
    tangent = np.eye(3,dtype=int)-proj
    strain,stress = vector.reshape(2,6,6)
    for strain_col,stress_col in zip(strain.T,stress.T):
        e = np.sum(strain_col[:,None,None]*RAW,axis=0)
        s = np.sum(stress_col[:,None,None]*RAW,axis=0)
        assert not np.any(tangent@e@tangent) and not np.any(s@proj)


def moments_at(n, check_material):
    ident = np.eye(3,dtype=int)
    eye = np.eye(6,dtype=int)
    r, rho = F(1,20), F(-7,75)
    j = raw_map([F(int(np.trace(e)),3)*ident for e in RAW])
    d = eye-j
    proj = np.outer(n,n)
    v = raw_map([F(int(np.trace(e)),6)*(3*proj-ident) for e in RAW])
    f0, f4 = [], []
    for e in RAW:
        tr, ne = int(np.trace(e)), np.sum(proj*e)
        mixed = proj@e+e@proj
        f0.append(tr*ident+3*mixed-15*ne*proj)
        f4.append(ne*proj-F(1,7)*(ne*ident+tr*proj+2*mixed)+F(1,35)*(tr*ident+2*e))
    f0 = raw_map(f0)
    minus = f0+30*raw_map(f4)
    s = F(507,500)*j+d+r*minus
    yh, xh = j-rho*v, j+2*rho*v
    assert np.array_equal(s@yh,xh)
    if check_material:
        expected = [[25,13,-17],[13,25,-17],[-17,-17,-8]]
        check = np.diag([0,0,0,-27,-27,12]).astype(object)
        check[:3,:3] = expected
        assert np.array_equal(minus,F(1,7)*check)
    crystal0, crystalh = paired(s@(d+yh),d+yh), paired(xh,yh)
    w = paired(j+2*v,j-v)
    wave0 = rho*w + paired(r*f0@d,np.zeros((6,6),dtype=int))
    check_wave(w,n)
    check_wave(wave0,n)
    z = paired(eye,eye)
    geom = rho*rho/(1-rho*rho)
    vectors = [crystal0,crystalh,wave0,w,z]
    coeffs = [F(1),geom,F(-1),-geom*rho*rho,F(-1)]
    # Use integer outer products and a common denominator at this node.
    terms = []
    for vector,coefficient in zip(vectors,coeffs):
        vec,denom = integer_matrix(vector.reshape(1,-1))
        terms.append((coefficient/(denom*denom),np.outer(vec,vec)))
    scale = math.lcm(*(coef.denominator for coef,_ in terms))
    matrix = sum(int(coef*scale)*term for coef,term in terms)
    return matrix,scale


def verify():
    import sympy as sp
    from hill_shear_slices import anisotropy, cubic_residual, traces
    rho = F(-7,75)
    assert F(507,500)+F(3,20)*rho == 1
    assert -F(3,10)-F(17,14)*rho == 2*rho
    terms = []
    for n,weight in sphere_cubature():
        mat,scale = moments_at(n,n==(0,0,1))
        terms.append((weight/scale,mat))
    scale = math.lcm(*(coef.denominator for coef,_ in terms))
    assert not np.any(sum(int(coef*scale)*mat for coef,mat in terms))
    axial = sp.diag(sp.Matrix([[25,13,-17],[13,25,-17],[-17,-17,-8]]),-27,-27,12)/140
    tr = sp.Matrix([1,1,1,0,0,0]); j = tr*tr.T/3
    material = sp.eye(6)+sp.Rational(7,500)*j+axial
    _,beta,contrast = anisotropy(material)
    b,h = traces(contrast)
    norm2 = F(sp.trace(contrast*contrast))
    cubic = F(cubic_residual(contrast,h))
    assert beta==1 and (b+3*h).is_zero_matrix and norm2==F(9,40) and cubic==F(544,300125*20**3)
    assert (sp.eye(6)*sp.Rational(3,2)-material).is_positive_definite
    delta = cubic**2/(60*10**20*F(3,2)*norm2**2)
    min_shear = 1/(2*(1-delta))
    assert min_shear-F(1,2) > F(5,10**35)
    return {"interior_bulk":{"quadratically_feasible_pair":["1/3","1/2"],"material_and_wave_moment_rank_at_most":2,
            "rational_sphere_nodes":len(terms),"checked_joint_covariance_entries":72**2,
            "physical_shear_lower_bound":str(min_shear),"physical_pair_clearance_exceeds":"5e-35"},
            "reuss_bulk":verify_reuss_corner()}


def cubic_lower_bound(s, bulk_eigenvalue):
    """Physical shear lower bound from the cubic contractions (79), (Q1) and (Q1b)."""
    import sympy as sp
    from hill_shear_slices import (D, alternating_cubic, anisotropy, cubic_residual,
                                  fully_symmetric_part, spectral_upper, traces)
    alpha,beta,f = anisotropy(s)
    if f.is_zero_matrix:
        return 1/(2*beta)
    b,h = traces(f)
    upper = spectral_upper(s)
    step = sp.S.Zero
    if not h.is_zero_matrix and (b+3*h).is_zero_matrix:
        step = cubic_residual(f,h)**2/(60*10**20*upper*sp.trace(f*f)**2)

    sym = f if h.is_zero_matrix else fully_symmetric_part(f)
    norm2 = sp.expand(sp.trace(sym*sym))
    remainder = f-sym
    full_error = sp.expand(sp.trace(remainder*remainder))
    shear_error = sp.expand(sp.trace(remainder*remainder*D))
    # The normalized error obtained by either cubic inequality is at most 1/3.
    if norm2==0 or (full_error>=norm2/288 and shear_error>=norm2/1080):
        return 1/(2*(beta-step))
    cubic = alternating_cubic(sym)
    if cubic==0:
        return 1/(2*(beta-step))

    threshold = sp.simplify(cubic**2/(36**2*norm2**3))
    field_floor = sp.S.Zero
    for root, power, factor in ((3,5,4500000000000),(7,13,21000)):
        low, high = sp.S.Zero, sp.S.One
        for _ in range(60):
            v = (low+high)/2
            x = v**root
            if (3*x+3*x*x+factor*v**power)**2 < threshold:
                low = v
            else:
                high = v
        field_floor = max(field_floor,low**root)
    residual = norm2*field_floor**2
    if h.is_zero_matrix:
        full = max(cubic**2/(2**128*norm2**2),residual/16)
        shear = residual/60
    else:
        full = residual/32-full_error
        shear = residual/120-shear_error
    step = max(step,(full/upper-alpha+1/bulk_eigenvalue)/5,shear/(5*upper))
    return 1/(2*(beta-step))


def check_projection_constants():
    """Compute both Gram spectra for transverse output at normal e3 in (Q1a)."""
    import sympy as sp
    indices = [quad for quad in itertools.combinations_with_replacement(range(3),4) if quad.count(2)<3]
    full, transverse, shear = [], [], []
    for quad in indices:
        def entry(i,j,k,l):
            if (i,j,k,l)==(2,2,2,2):
                return -sum(tuple(sorted((p,p,q,q)))==quad for p,q in itertools.product(range(3),repeat=2))
            return int(tuple(sorted((i,j,k,l)))==quad)
        full.append([entry(*row) for row in itertools.product(range(3),repeat=4)])
        rows = list(itertools.product(range(2),range(2),range(3),range(3)))
        transverse.append([entry(*row) for row in rows])
        shear.append([entry(i,j,k,l)-(sp.Rational(k==l,3)*sum(entry(i,j,p,p) for p in range(3)))
                      for i,j,k,l in rows])
    a,t,d = (m*m.T for m in map(sp.Matrix,(full,transverse,shear)))
    x = sp.Symbol('x')
    expected = ((x-6)**2*(x-2)**4*(x-1)**4*(3*x*x-53*x+90)/3,
                (x-2)**4*(x-1)**2*(x*x-62*x+135)*(x*x-14*x+18)**2)
    for gram,polynomial in zip((t,d),expected):
        assert (gram.inv()*a).charpoly(x).as_expr()==sp.expand(polynomial)
    # The two directional Hilbert transforms in (Q1b) have a degree-nine
    # angular kernel. Its inverse sign-transform norm is a rational integral.
    overlap = x*((4*x**4-3*x*x)**2+x**6)
    mass = sp.S.Zero
    for l in (1,3,5,7,9):
        legendre = sp.legendre(l,x)
        eigenvalue = sp.integrate(legendre,(x,0,1))
        mass += (2*l+1)*sp.integrate(overlap*legendre,(x,0,1))/eigenvalue**2
    assert mass==sp.Rational(30336,49) and 242**2*mass<6022**2 and 6023**8<21000**7


def check_rank_one_gram(s, g):
    """Project the full 72-by-72 material-minus-wave covariance onto its rotation invariants."""
    import sympy as sp
    metric = sp.diag(1,1,1,sp.sqrt(2),sp.sqrt(2),sp.sqrt(2))
    raw = lambda m: (metric.inv()*m*metric).applyfunc(sp.expand)
    vector = lambda x,y: x.reshape(36,1).col_join(y.reshape(36,1))
    material = vector(raw(s),sp.eye(6))
    wave = vector(raw(g)/4,sp.zeros(6))
    mean = vector(sp.eye(6),sp.eye(6))
    check_wave(np.array(wave.T.tolist()[0],dtype=object),[0,0,1])
    residual = sp.SparseMatrix(material*material.T-wave*wave.T-mean*mean.T)
    generators = []
    for i in range(3):
        skew = np.zeros((3,3),dtype=int)
        skew[(i+1)%3,(i+2)%3] = -1
        skew[(i+2)%3,(i+1)%3] = 1
        d = sp.Matrix(raw_map([skew@e-e@skew for e in RAW]))
        action = sp.kronecker_product(d,sp.eye(6))-sp.kronecker_product(sp.eye(6),d.T)
        generators.append(sp.SparseMatrix(sp.diag(action,action)))
    # The squared infinitesimal rotations have eigenvalue -l(l+1) on spin l.
    # Each load map has tensor order four, so its squared moment has l <= 8.
    for l in range(1,9):
        projected = l*(l+1)*residual
        for generator in generators:
            derivative = generator*residual+residual*generator.T
            projected += generator*derivative+derivative*generator.T
        residual = projected
    assert residual.is_zero_matrix


def verify_reuss_corner():
    import sympy as sp
    from hill_shear_slices import alternating_cubic, anisotropy, traces
    f = sp.diag(sp.Matrix([[17,2,-5],[2,-12,-4],[-5,-4,9]]),-8,-10,4)/14
    b,h = traces(f)
    norm2 = sp.trace(f*f)
    assert anisotropy(f)[:2]==(0,0) and h.is_zero_matrix
    assert norm2==4 and b.dot(b)==2
    unit = sp.eye(6)
    normal = sp.Matrix([0,0,1,0,0,0])
    mixed = sp.Matrix([0,0,0,0,sp.sqrt(2),0])
    g = normal*mixed.T+mixed*normal.T
    bg,hg = traces(g)
    assert sp.trace(g*g)==norm2 and bg.dot(bg)==b.dot(b)
    assert hg.is_zero_matrix and anisotropy(g)[:2]==(0,0)
    assert g[[0,1,5],:].is_zero_matrix and alternating_cubic(f)==-sp.Rational(1179,343)
    s = unit+f/4
    check_rank_one_gram(s,g)
    floor = cubic_lower_bound(s,sp.S.One)
    check_projection_constants()
    assert floor>sp.Rational(1,2)+sp.Rational(15,10**11)
    universal = cubic_lower_bound(s,3*sp.Rational(23080,66321))
    assert universal>sp.Rational(1,2)+sp.Rational(4,10**11)
    d, perturbation = sp.Rational(5,10**12), sp.Rational(5,10**15)
    bulk_width = 3*sp.Rational(23080,66321)-1
    assert sp.Rational(1,25) < bulk_width < sp.Rational(1,20)
    assert bulk_width*(d/4)*sp.Rational(20,21)**2 > d/200 > 4*perturbation
    assert (1-perturbation)*universal > sp.Rational(1,2)+7*d
    altered = s+sp.diag(0,0,0,1,-1,0)/10**6
    trace = sp.Matrix([1,1,1,0,0,0])
    altered_bulk_max = trace.dot(altered.inv()*trace)/3
    bb,hh = traces(anisotropy(altered)[2])
    assert not hh.is_zero_matrix and not (bb+3*hh).is_zero_matrix
    assert cubic_lower_bound(altered,altered_bulk_max)>sp.Rational(1,2)+sp.Rational(2,10**11)
    corners = quadratic_corners({"stiffness":s.inv().tolist()})
    assert corners["reuss"]["joint_quadratic_feasible"] and corners["reuss"]["pair"]==["1/3","1/2"]
    axes = [unit[:,i] for i in range(6)]
    for is_voigt,p,q,t in ((False,axes[2],axes[4],axes[3]),(True,(axes[0]+axes[1])/sp.sqrt(2),
                            (axes[0]-axes[1])/sp.sqrt(2),axes[5])):
        vals = []
        for wave in (p*q.T+q*p.T,q*q.T-t*t.T):
            bb,hh = traces(wave)
            vals.append((sp.trace(wave*wave),bb.dot(bb),hh.dot(hh),bb.dot(hh)))
        assert vals==([(2,2,0,0),(2,0,0,0)] if is_voigt else [(2,1,0,0),(2,0,2,0)])
    return {"quadratically_feasible_pair":["1/3","1/2"],"material_and_wave_moment_rank":1,
            "checked_joint_covariance_entries":72**2,
            "alternating_cubic_unscaled":"-1179/343","physical_shear_lower_bound":str(floor),
            "physical_shear_lower_bound_at_every_bulk":str(universal)}


def quadratic_corners(problem):
    """Equation (Q3) for both joint Hill corners of a rational Kelvin crystal."""
    import sympy as sp
    from hill_shear_slices import anisotropy, traces
    c,s = (sp.Matrix(m.tolist()) for m in crystal_matrices(problem))
    result = {}
    for material,name,eps in ((s,"reuss",-1),(c,"voigt",1)):
        alpha,beta,p = anisotropy(material)
        b,h = traces(p)
        norm,bb,hh,bh = (sp.simplify(z) for z in (sp.trace(p*p),b.dot(b),h.dot(h),b.dot(h)))
        feasible = (bh==0 and norm==2*bb+hh) if eps<0 else (hh==0 and norm>=bb)
        result[name] = {"pair":list(map(str,(alpha**eps/3,beta**eps/2))),
                        "joint_quadratic_feasible":bool(feasible),
                        "invariants":dict(zip(("norm_squared","B_squared","H_squared","B_dot_H"),
                                              map(str,(norm,bb,hh,bh))))}
    return result


if __name__ == "__main__":
    if sys.argv[1:] == ["--crystal"]:
        print(json.dumps(quadratic_corners(json.load(sys.stdin,parse_float=F)),indent=2))
    elif sys.argv[1:] in ([],["--check-example"]):
        print(json.dumps(verify(),indent=2))
    else:
        sys.exit("Use --crystal for rational Kelvin input on standard input, or --check-example.")
