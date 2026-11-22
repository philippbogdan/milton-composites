"""Two-sided continuum shear certificates for a two-scale isotropic honeycomb."""

import argparse
from fractions import Fraction as Q
from math import comb, lcm

import numpy as np

from verify_honeycomb_fourth_field import (
    exact_gradients, floating_gradient, make_mesh, solve_periodic, sparse_system, stiffness_matrix,
)


def phase_tensor(phase):
    k,m = map(Q,phase)
    return np.array([[k+m,k-m,0],[k-m,k+m,0],[0,0,3*m]],dtype=object)


def tensors(matrix, core):
    cm,cc = phase_tensor(matrix),phase_tensor(core)
    mean, contrast = (cc+cm)*Q(1,2), cc-cm
    result = {-1:cc,-2:cm}
    for i,(a,b) in enumerate(((Q(1),Q(0)),(Q(1,2),Q(1,2)),(-Q(1,2),Q(1,2)))):
        jump = np.array([[a,0],[0,3*b],[b,a]],dtype=object)
        block = jump.T@mean@jump
        d = block[0,0]*block[1,1]-block[0,1]**2
        inv = np.array([[block[1,1],-block[0,1]],[-block[0,1],block[0,0]]],dtype=object)/d
        correction = contrast@jump
        result[i] = mean-Q(1,4)*correction@inv@correction.T
    return result


def displacement(mesh, nodes, n, materials):
    keys, data = [], []
    rhs = np.zeros(2*nodes)
    area = sum(len(ids)*den for ids,_,_,den,_ in mesh)
    for ids,nx,ny,den,region in mesh:
        gx,gy = floating_gradient(nx,den),floating_gradient(ny,den)
        zz = np.zeros(3)
        strain = np.block([[gx,zz],[zz,gy],[gy/3,gx]])
        tensor = np.asarray(materials[region],dtype=float)
        dofs = np.hstack([ids,ids+nodes])
        stiff = (den/area)*strain.T@tensor@strain
        local = -(den/area)*strain.T@(tensor[:,0]-tensor[:,1])
        keys.append((dofs[:,:,None]*(2*nodes)+dofs[:,None,:]).ravel())
        data.append(np.tile(stiff.ravel(),len(ids)))
        np.add.at(rhs,dofs.ravel(),np.tile(local,len(ids)))
    system = sparse_system(keys,data,2*nodes)
    u, = solve_periodic(system,[rhs],2*n)
    a,b = np.split(u,2)
    return a-a.mean(),b-b.mean()


def inner(a,b):
    return int(a.astype(object)@b.astype(object))


def energy_coordinate(a,b,ids,nx,ny,den,scale):
    ax,ay,bx,by = exact_gradients(a,b,ids,nx,ny,den,scale)
    h = 3*den*scale
    return np.column_stack((h+3*ax,-h+3*by,ay+3*bx)).astype(object),h


def integer_tensor(tensor):
    cden = lcm(*(Q(q).denominator for q in tensor.ravel()))
    return np.array([[int(q*cden) for q in row] for row in tensor],dtype=object),cden


def shear_interval(matrix, core, f, n):
    """Exact rational lower/upper bounds from rounded primal and stress trials."""
    matrix, core = tuple(map(Q,matrix)),tuple(map(Q,core))
    if min(*matrix,*core)<=0:
        raise ValueError("Phase moduli must be positive.")
    f = Q(f)
    if not 0<f<1 or n<1:
        raise ValueError("The fraction must be interior and the mesh size positive.")
    harmonic = 1/(f/core[1]+(1-f)/matrix[1])
    arithmetic = f*core[1]+(1-f)*matrix[1]
    if min(f,1-f)<Q(1,10**135):
        # The moving triangle gradients cannot be squared in the proposal solver.
        return harmonic,arithmetic
    modulus_scale = max(*matrix,*core)
    matrix,core = [tuple(v/modulus_scale for v in phase) for phase in (matrix,core)]
    mesh,area,nodes = make_mesh(f,n)
    materials = tensors(matrix,core)
    # Use a better-conditioned trial material when needed. Its nodal values
    # are tested below against the exact physical tensors, including soft phases.
    proposal = materials
    if min(*matrix,*core)<Q(1,10**8):
        proposal = tensors(*(tuple(max(v,Q(1,10**8)) for v in ph) for ph in (matrix,core)))
    scale = 10**7
    a,b = (np.rint(v*scale).astype(np.int64) for v in displacement(mesh,nodes,n,proposal))
    rhs = np.zeros((2,nodes))
    energy = Q(0)
    mean = [Q(0),Q(0),Q(0)]
    stress = []
    for ids,nx,ny,den,region in mesh:
        x,h = energy_coordinate(a,b,ids,nx,ny,den,scale)
        ints,cden = integer_tensor(materials[region])
        g = x@ints
        weight = Q(den,area)
        energy += weight*sum(inner(x[:,j],g[:,j]) for j in range(3))/(h*h*cden)
        # Physical diagonal stresses and shear/sqrt(3), with a common denominator.
        rr = [3*g[:,0],3*g[:,1],g[:,2]]
        stress_den = 3*h*cden
        for j in range(3):
            mean[j] += weight*int(rr[j].sum())/stress_den
        stress.append((rr,stress_den))
        r0,r1,r2 = (np.asarray(v/stress_den,dtype=float)[:,None] for v in rr)
        nx,ny = floating_gradient(nx,area),floating_gradient(ny,area)
        for loads,local in zip(rhs,(-r2*nx+r0*ny/3,-r1*nx+r2*ny)):
            np.add.at(loads,ids.ravel(),local.ravel())

    streams = solve_periodic(stiffness_matrix(mesh,nodes),rhs,n)
    c,d = (np.rint(v*scale).astype(np.int64) for v in streams)
    err = Q(0)
    for (ids,nx,ny,den,_),(rr,stress_den) in zip(mesh,stress):
        cx,cy,dx,dy = exact_gradients(c,d,ids,nx,ny,den,scale)
        h = 3*den*scale
        tr = [3*cy,-3*dx,-3*cx,dy]
        for target,trial,w in zip((rr[0],rr[1],rr[2],rr[2]),tr,(1,1,3,3)):
            diff = target*h-trial.astype(object)*stress_den
            err += Q(w*den,area*(h*stress_den)**2)*inner(diff,diff)
    err -= mean[0]**2+mean[1]**2+6*mean[2]**2
    assert err>=0
    return (max(harmonic,modulus_scale*(energy-err/min(*matrix,*core))/4),
            min(arithmetic,modulus_scale*energy/4))


def fixed_displacement_gram(matrix, core, fraction, subdivisions):
    """Mean strain products in each fitted region for one rounded displacement."""
    mesh, area, nodes = make_mesh(fraction, subdivisions)
    materials = tensors(matrix, core)
    scale = 10**7
    a, b = (np.rint(v*scale).astype(np.int64)
            for v in displacement(mesh, nodes, subdivisions, materials))
    gram = {region: np.zeros((3,3), dtype=object) for region in materials}
    for ids, nx, ny, den, region in mesh:
        strain, h = energy_coordinate(a, b, ids, nx, ny, den, scale)
        gram[region] += Q(den, 4*area*h*h)*(strain.T@strain)
    return gram


def fixed_shear_energy(gram, matrix, core):
    """Evaluate this same displacement using the exact fine layer tensors."""
    materials = tensors(matrix, core)
    return sum((gram[region]*tensor).sum() for region, tensor in materials.items())


def check_opposed_shear_line():
    from finite_staircase_sections import PLANAR_OPPOSED_SHEAR_LINE

    matrix = (Q(1,10), Q(1))
    anchor = Q(1,125)
    step = anchor/10000
    gram = fixed_displacement_gram(matrix, (Q(1), anchor), Q(1,2), 120)
    def energy(n):
        return fixed_shear_energy(gram, matrix, (Q(1), n))
    center = energy(anchor)
    forward = (energy(anchor+step)-center)/step
    backward = (center-energy(anchor-step))/step
    intercept, slope = PLANAR_OPPOSED_SHEAR_LINE
    # Concavity traps a supergradient between the forward and backward secants.
    assert forward <= backward <= slope
    assert center-anchor*forward <= intercept
    print("The two rational secants certify the shear line", intercept, "+", slope, "* n.")


def fraction_polynomial(n=24,anchor=Q(1,2)):
    """Exact quartic f(1-f) times the energy/4 of a single transported trial."""
    import sympy as sp
    f = sp.symbols("f")
    base,_,nodes = make_mesh(anchor,n)
    materials = tensors((2,2),(1,1))
    scale = 10**7
    a,b = (np.rint(v*scale).astype(np.int64) for v in displacement(base,nodes,n,materials))
    points = []
    for weight in [Q(j,20) for j in range(8,13)]:
        mesh,area,_ = make_mesh(weight,n)
        energy = Q(0)
        for (ids,*_), (_,nx,ny,den,region) in zip(base,mesh):
            x,h = energy_coordinate(a,b,ids,nx,ny,den,scale)
            ints,cden = integer_tensor(materials[region])
            g = x@ints
            energy += Q(den,area*h*h*cden)*sum(inner(x[:,j],g[:,j]) for j in range(3))
        points.append((weight,weight*(1-weight)*energy/4))
    return f,sp.Poly(sp.interpolate(points,f),f)


def positive_bernstein(poly,variable,left,right):
    import sympy as sp
    power = sp.Poly(poly.subs(variable,left+(right-left)*variable),variable)
    d = power.degree()
    return all(sum(power.nth(j)*comb(i,j)/comb(d,j) for j in range(i+1))>0
               for i in range(d+1))


def check_fraction_range(first,last,denominator,mesh=24,margin=Q(1,100000)):
    """Certify a shear separation on a full range of u=sqrt(matrix fraction)."""
    import sympy as sp
    from finite_staircase_sections import moment_data,gaussian_sums,elastic
    u=sp.symbols("u")
    f=1-u*u
    data=moment_data(sp.Integer(2),sp.Integer(2),f,2*u-u*u,2)
    h,v=data[:2]
    _,sr=gaussian_sums(*data)
    z=2*u-u*u
    floor=2-2*f*(4+z)/(8-3*u*u+(2-u*u)*z)
    assert sp.cancel(elastic(2,1,f,h,v,sr)-floor)==0
    num,den=sp.fraction(sp.cancel(floor-margin))
    if den.subs(u,Q(1,2))<0:
        num,den=-num,-den
    assert positive_bernstein(den,u,Q(first,denominator),Q(last,denominator))
    for j in range(first,last):
        a,b=Q(j,denominator),Q(j+1,denominator)
        anchor=1-((a+b)/2)**2
        t,trial=fraction_polynomial(mesh,anchor)
        gap=sp.expand(num*f*(1-f)-den*trial.as_expr().subs(t,f))
        if not positive_bernstein(gap,u,a,b):
            raise ArithmeticError(f"Fraction interval u in [{a},{b}] did not certify")


def check_twofold():
    for matrix,core,left,right in [
        ((1,1),(2,2),"1.36812583","1.36814048"),
        ((2,2),(1,1),"1.37554650","1.37557576"),
    ]:
        lo,hi = shear_interval(matrix,core,Q(1,2),48)
        assert Q(left)<lo<=hi<Q(right)
    target = Q(260,189)
    assert Q("1.37557576")<target<Q(18,13)
    assert 640-457*target>0 and (640-457*target)**2>128
    from finite_staircase_sections import attainable_interval
    for phases,left,right in [
        (((1,1),(2,2)),"1.36953120","1.37637072"),
        (((2,1),(1,2)),"1.36942202","1.37623103")
    ]:
        lo,hi = attainable_interval(2,*phases,Q(1,2),Q(99,70),honeycomb_mesh=64)
        assert lo<Q(left)<Q(right)<hi
    print("Physical edge enclosures, the nonlaminate rational point and both interior coatings verified.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix",nargs=2,default=("1","1"))
    parser.add_argument("--core",nargs=2,default=("2","2"))
    parser.add_argument("--fraction",type=Q,default=Q(1,2))
    parser.add_argument("--mesh",type=int,default=24)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--check-contrast-line", action="store_true",
                        help="rebuild the fixed displacement and its two shear secants")
    parser.add_argument("--check-fractions",action="store_true",
                        help="verify the continuum of prescribed concentrations")
    args=parser.parse_args()
    if args.check_contrast_line:
        check_opposed_shear_line()
    elif args.check_fractions:
        check_fraction_range(56,60,160,mesh=32)
        check_fraction_range(30,36,80)
        check_fraction_range(18,30,40)
        check_fraction_range(150,152,200,mesh=32)
        print("A shear gap greater than 1/100000 verified over the entire prescribed fraction interval.")
    elif args.check:
        check_twofold()
    else:
        lo,hi=shear_interval(args.matrix,args.core,args.fraction,args.mesh)
        units=10**12
        low_print=(lo*units).__floor__()/units
        high_print=(hi*units).__ceil__()/units
        print(f"Honeycomb shear in [{low_print:.12f}, {high_print:.12f}].")
