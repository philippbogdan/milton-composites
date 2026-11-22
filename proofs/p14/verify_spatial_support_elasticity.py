"""Continuum shear and bulk trials for a graded spatial coating."""

import numpy as np

from verify_graded_planar_cell import jackson, pair_mean
from verify_graded_spatial_cell import multiply, project, projection, spatial_bounds
from verify_graded_twofold import frequencies
from verify_spatial_graded_angles import transform3
from verify_spatial_support_cells import UNIT, load


def nodal_coating(density,atoms,mass,*,matrix=(1,1)):
    th = density/UNIT
    assert 0<=density.min()<=density.max()<=UNIT and density.sum(dtype=np.int64)==density.size*UNIT//2
    assert mass.min()>=0 and np.all(mass.sum(axis=-1)==UNIT)
    lengths = np.sum(atoms.astype(np.int64)**2,axis=-1)
    assert lengths.min()>(UNIT-2)**2 and lengths.max()<(UNIT+2)**2
    out = {(i,j):np.zeros_like(th) for i in range(6) for j in range(i,6)}
    for p in range(mass.shape[-1]):
        normal = np.moveaxis(atoms[...,p,:],-1,0)
        for ij,value in projection(normal,*matrix).items():
            out[ij] += mass[...,p]/UNIT*value
    return th,{ij:(1-th)*value for ij,value in out.items()}


def coefficients(density,atoms,mass):
    size,degree = 32,30
    k = np.arange(-degree,degree+1)
    grid = np.ix_(k%size,k%size,k%size)
    w = jackson(degree+2)
    window = w[:,None,None]*w[None,:,None]*w[None,None,:]
    def coeff(a):
        return transform3(a.astype(complex),-1)[grid]*window/a.size
    th,normal = nodal_coating(density,atoms,mass)
    return k,coeff(th),{ij:coeff(value) for ij,value in normal.items()}


def sample(values,k,size,checked):
    buf = np.zeros((size,)*3,dtype=complex)
    assert len(set(k%size))==len(k)
    buf[np.ix_(k%size,k%size,k%size)] = values
    return transform3(buf,1).real if checked else np.fft.ifftn(buf).real*size**3


def local_pencil(th,normal,c0,strain,contrast=2):
    delta = (contrast-1) if c0==1 else (1-contrast)
    base,b,t = (c0,1,delta) if strain else (1/c0,1/c0,-delta)
    entries = {ij:delta*value/c0 for ij,value in normal.items()}
    for i in range(6):
        entries[i,i] += 1 + (0 if strain else delta*th/c0)
    return entries,base,b,t


def linear_refinement(values):
    """Sample the periodic trilinear interpolant on a twice-finer cubic grid."""
    for axis in range(3):
        old = np.moveaxis(values,axis,0)
        refined = np.empty((2*len(old),*old.shape[1:]))
        refined[::2] = old
        refined[1::2] = (old+np.roll(old,-1,axis=0))/2
        values = np.moveaxis(refined,0,axis)
    return values


def voxel_energies(data,hard_core,refined=False,*,contrast=2,n=64,lower_shear=None):
    th,normal = nodal_coating(*data)
    if refined:
        th = linear_refinement(th)
        normal = {ij:linear_refinement(v) for ij,v in normal.items()}
    assert contrast in (2,10)
    c0 = 1 if hard_core else contrast
    def tensor_at(strain):
        entries,base,b,t = local_pencil(th,normal,c0,strain,contrast)
        mat = np.stack([np.stack([entries[min(i,j),max(i,j)] for j in range(6)],axis=-1)
                        for i in range(6)],axis=-2)
        inverse = np.linalg.inv(mat)
        assert abs(inverse).max()<contrast+.000001 and abs(mat@inverse-np.eye(6)).max()<1e-14
        tensor = base*np.eye(6)+t*b*b*th[...,None,None]*inverse
        return {ij:tensor[...,ij[0],ij[1]] for ij in entries}
    if lower_shear is None:
        lower_shear = hard_core
    return spatial_bounds(tensor_at,lower_shear=lower_shear,coarse_proposal=True,n=n,contrast=contrast,
                          allowance=2e-6 if contrast==2 else .0005,iterations=8 if contrast==2 else 28)


def opposed_voxel_energies(data, matrix, core, *, lower_shear, n=64, refined=True):
    """Continuum trials for a half-volume spatial coating with opposite phase ordering."""
    contrast = max(matrix)
    assert contrast in (2,10) and set(matrix)=={1,contrast} and core==matrix[::-1]
    th, green = nodal_coating(*data,matrix=matrix)
    if refined:
        th = linear_refinement(th)
        green = {ij:linear_refinement(value) for ij,value in green.items()}
    pencil = np.stack([np.stack([green[min(i,j),max(i,j)] for j in range(6)],axis=-1)
                       for i in range(6)],axis=-2)
    del green
    base = np.array([matrix[0]]+[matrix[1]]*5)
    delta = np.array([core[0]]+[core[1]]*5)-base
    pencil += np.diag(1/delta)
    inverse = np.linalg.inv(pencil)
    assert np.max(abs(pencil@inverse-np.eye(6)))<2e-12
    assert np.max(abs(inverse)) < contrast*(contrast-1)+1e-6
    stiffness = np.diag(base)+th[...,None,None]*inverse
    del pencil,inverse
    compliance = np.linalg.inv(stiffness)
    assert np.max(abs(stiffness@compliance-np.eye(6)))<2e-13
    def tensor_at(strain):
        full = stiffness if strain else compliance
        return {(i,j):full[...,i,j] for i in range(6) for j in range(i,6)}
    return spatial_bounds(tensor_at,lower_shear=lower_shear,coarse_proposal=True,n=n,
                          contrast=contrast,allowance=3e-6 if contrast==2 else .0006,
                          iterations=10 if contrast==2 else 32)


def energies(data,hard_core,checked=True):
    n,size = 64,128
    k,th_co,normal_co = coefficients(*data)
    th = sample(th_co,k,n,False)
    normal = {ij:sample(v,k,n,False) for ij,v in normal_co.items()}
    full_th = sample(th_co,k,size,True) if checked else th
    full_normal = {ij:sample(v,k,size,True) for ij,v in normal_co.items()} if checked else normal
    assert full_th.min()>-1e-8 and full_th.max()<1.000001
    c0 = 1 if hard_core else 2
    freq = frequencies(n)
    wave = projection(np.stack(np.meshgrid(freq,freq,freq,indexing="ij")))
    output = []
    for strain in (True,False):
        pencil,base,b,t = local_pencil(th,normal,c0,strain)
        full,_,_,_ = local_pencil(full_th,full_normal,c0,strain)
        array = np.stack([np.stack([pencil[min(i,j),max(i,j)] for j in range(6)],axis=-1)
                          for i in range(6)],axis=-2)
        inv = np.linalg.inv(array)
        mat = base*np.eye(6)+t*th[...,None,None]*b*b*inv
        tests = []
        for j in (range(6) if t<0 else [0]):
            co = np.zeros((6,n,n,n),dtype=complex)
            co[j,0,0,0] = 1
            for _ in range(9):
                e = np.fft.ifftn(co,axes=(1,2,3)).real*n**3
                force = np.einsum("...ij,j...->i...",mat,e)/(1.5 if strain else .75)-e
                co = -project(np.fft.fftn(force,axes=(1,2,3))/n**3,wave,strain)
                co[j,0,0,0] = 1
            field = np.fft.ifftn(co,axes=(1,2,3)).real*n**3
            aux = b*np.einsum("...ij,j...->i...",inv,field)
            if checked:
                checked_fields = []
                cutoff = 18 if t>0 else 31
                assert (3 if t>0 else 2)*30+2*cutoff<size
                band = abs(freq)<=cutoff
                for mechanical,vectors in ((True,field),(False,aux)):
                    assert abs(vectors).max()<8
                    dyadic = np.rint(vectors*2**30)/2**30
                    co = np.stack([transform3(v.astype(complex),-1)/n**3 for v in dyadic])
                    if mechanical:
                        co = project(co,wave,strain)
                        co[j,0,0,0] = 1
                    checked_fields.append([sample(v[np.ix_(band,band,band)],freq[band],size,True)
                                           for v in co])
                field,aux = checked_fields
            by = multiply(full,aux)
            assert max(np.max(abs(v)) for v in (*field,*aux))<8
            energy = base*sum(v*v for v in field)
            energy += t*full_th*sum((2*b*v-yb)*y for v,yb,y in zip(field,by,aux))
            if t>0:
                energy += c0*full_th*sum((b*v-yb)**2 for v,yb in zip(field,by))
            tests.append(pair_mean(energy)+(2e-6 if checked else 0))
        output.append(tests)
    primal,dual = output
    shear = 1/np.mean(dual[1:]) if hard_core else np.mean(primal[1:])
    return 1/dual[0],primal[0],shear


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label")
    parser.add_argument("--soft-core",action="store_true")
    parser.add_argument("--voxels",action="store_true")
    parser.add_argument("--refined-voxels",action="store_true")
    parser.add_argument("--contrast",type=int,choices=(2,10),default=2)
    parser.add_argument("--grid",type=int,choices=(32,64),default=64)
    args = parser.parse_args()
    if args.voxels or args.refined_voxels:
        kl,ku,shear = voxel_energies(load(args.label),not args.soft_core,args.refined_voxels,
                                     contrast=args.contrast,n=args.grid)
    else:
        if args.contrast!=2 or args.grid!=64:
            parser.error("The smooth trial uses contrast 2 and grid 64")
        kl,ku,shear = energies(load(args.label),not args.soft_core)
    from spatial_support_sections import GRAIN_BOXES
    geometry = "refined voxels" if args.refined_voxels else ("voxels" if args.voxels else "smooth")
    box = GRAIN_BOXES.get((args.label,not args.soft_core,geometry))
    if box is not None and args.contrast==2 and args.grid==64:
        low,high,m = map(float,box)
        assert low<kl<=ku<high and (shear<m if args.soft_core else shear>m)
    print(kl,ku,shear)
