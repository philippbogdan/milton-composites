"""Continuum energy trials and exact bulk sections for a graded spatial laminate."""

from fractions import Fraction as F
from pathlib import Path
import numpy as np

from verify_graded_planar_cell import pair_mean
from verify_graded_twofold import frequencies, sinc_window
from verify_spatial_graded_angles import transform3


def basis():
    # C0^(1/2) applied to an orthonormal hydrostatic/deviatoric basis.
    result = [np.eye(3), np.diag([-1.,-1.,2.])/np.sqrt(3), np.diag([1.,-1.,0.])]
    for i,j in ((0,1),(0,2),(1,2)):
        f = np.zeros((3,3))
        f[i,j] = f[j,i] = 1
        result.append(f)
    return np.array(result)


def projection(vector, bulk=1, shear=1):
    """Normalized strain Green matrix, an orthogonal projection for bulk=shear=1."""
    n = np.asarray(vector,dtype=float)
    norm2 = np.maximum(1,np.sum(n*n,axis=0))
    rows = np.einsum("iab,b...->ia...",basis(),n)
    axial = np.sum(rows*n[None,...],axis=1)/norm2
    longitudinal = (3*bulk+shear)/(3*bulk+4*shear)
    return {(i,j):(np.sum(rows[i]*rows[j],axis=0)/norm2-longitudinal*axial[i]*axial[j])/shear
            for i in range(6) for j in range(i,6)}


def multiply(tensor, vectors):
    return np.stack([sum(tensor[min(i,j),max(i,j)]*vectors[j] for j in range(6))
                     for i in range(6)])


def refine_pixels(t, v):
    """Trilinear densities and locally aligned integer directions on a refined grid."""
    factor = 2
    size = t.shape[0]*factor
    theta = np.empty((size,)*3)
    directions = np.empty((3,size,size,size))
    for offset in np.ndindex((factor,)*3):
        local_t = np.zeros_like(t)
        local_v = np.zeros_like(v)
        for corner in np.ndindex((2,)*3):
            weight = int(np.prod([r if c else factor-r for c,r in zip(corner,offset)]))
            shift = tuple(-c for c in corner)
            other = np.roll(v,shift,axis=(1,2,3))
            sign = np.where(np.sum(v*other,axis=0) < 0,-1,1)
            local_v += weight*other*sign
            local_t += weight*np.roll(t,shift,axis=(0,1,2))
        slices = tuple(slice(r,None,factor) for r in offset)
        theta[slices] = local_t/(4096*factor**3)
        directions[(slice(None),)+slices] = local_v
    assert theta.mean() == .5 and np.min(np.sum(directions**2,axis=0)) > 1
    return theta,directions


def voxel_tensor(strain):
    with np.load(Path(__file__).with_name("spatial_graded_edge.npz")) as cell:
        t = cell["density"].astype(np.int64)
        v = np.moveaxis(cell["normal"].astype(np.int64),-1,0)
    assert t.shape == (32,)*3 and v.shape == (3,*t.shape)
    assert t.min() >= 0 and t.max() <= 4096 and t.sum() == 2048*t.size
    norm2 = np.sum(v*v,axis=0)
    assert norm2.min() > 1021**2 and norm2.max() < 1027**2
    th,v = refine_pixels(t,v)
    h, a = 2/(2-th), 1+th
    if not strain:
        h,a = 1/h,1/a
    return {(i,j):(a if i == j else 0)+(h-a)*p for (i,j),p in projection(v).items()}


def voxel_projection(pixels, n):
    m = pixels.shape[0]
    k = frequencies(n) % m
    window = sinc_window(n,m)
    c = transform3(pixels.astype(complex),-1)[np.ix_(k,k,k)]/pixels.size
    c *= window[:,None,None]*window[None,:,None]*window[None,None,:]
    c[n//2] = c[:,n//2] = c[:,:,n//2] = 0
    return transform3(c,1).real


def project(coeff, wave, strain):
    pv = multiply(wave,coeff)
    out = pv if strain else coeff-pv
    n = out.shape[1]
    out[:,0,0,0] = out[:,n//2,:,:] = out[:,:,n//2,:] = out[:,:,:,n//2] = 0
    return out


def spatial_bounds(tensor_at=voxel_tensor, *, lower_shear=False, allowance=2e-7,
                   coarse_proposal=False, n=64, contrast=2, iterations=8):
    assert n in (32,64) and 1<contrast<=10
    quad = 2*n
    k = frequencies(n)
    wave = projection(np.stack(np.meshgrid(k,k,k,indexing="ij")))
    grid = np.ix_(k%quad,k%quad,k%quad)
    proposal_n = n if coarse_proposal else quad
    trial_grid = np.ix_(k%proposal_n,k%proposal_n,k%proposal_n)
    answers = []
    for strain in (True,False):
        pixels = tensor_at(strain)
        material = {ij:voxel_projection(c,quad) for ij,c in pixels.items()}
        proposal = ({ij:voxel_projection(c,n) for ij,c in pixels.items()}
                    if coarse_proposal else material)
        tensor_cap = 4 if contrast==2 else 32
        field_cap = 8 if contrast==2 else 16
        assert max(np.max(abs(v)) for v in material.values()) < tensor_cap
        reference = (1+contrast)/2 if strain else (1+1/contrast)/2
        loads = []
        for load in (range(6) if strain!=lower_shear else [0]):
            coeff = np.zeros((6,n,n,n),dtype=complex)
            coeff[load,0,0,0] = 1
            for _ in range(iterations):
                full = np.zeros((6,proposal_n,proposal_n,proposal_n),dtype=complex)
                full[:,trial_grid[0],trial_grid[1],trial_grid[2]] = coeff
                field = np.fft.ifftn(full,axes=(1,2,3)).real*(proposal_n**3)
                del full
                flux = multiply(proposal,field)/reference-field
                del field
                spectrum = np.fft.fftn(flux,axes=(1,2,3))[:,trial_grid[0],trial_grid[1],trial_grid[2]]/proposal_n**3
                del flux
                coeff = -project(spectrum,wave,strain)
                coeff[load,0,0,0] = 1
            trial = np.fft.ifftn(coeff,axes=(1,2,3)).real*n**3
            assert np.max(abs(trial)) < field_cap
            lattice = np.rint(trial*(2**30))/(2**30)
            coeff = project(np.stack([transform3(x.astype(complex),-1) for x in lattice])/n**3,
                            wave,strain)
            coeff[load,0,0,0] = 1
            field = []
            for v in coeff:
                full = np.zeros((quad,)*3,dtype=complex)
                full[grid] = v
                field.append(transform3(full,1).real)
            assert max(np.max(abs(v)) for v in field) < field_cap
            energy = sum((1 if i == j else 2)*c*field[i]*field[j]
                         for (i,j),c in material.items())
            loads.append(pair_mean(energy)+allowance)
        answers.append(loads)
    primal,dual = answers
    shear = 5/sum(dual[1:]) if lower_shear else sum(primal[1:])/5
    return 1/dual[0],primal[0],shear


def exact_sections():
    from finite_staircase_sections import at_bulk, attainable_interval
    from spatial_four_tests import exact_four_test_fiber

    left = F(24,17),F(123,88)
    grain = F("1.43615230"),F("1.41796009")
    rows = [(F(1433,1000),"1.41534485","1.42012832"),
            (F(287,200),"1.41700411","1.42187139"),
            (F(359,250),"1.41783374","1.42274296"),
            (F(28723,20000),"1.41795819","1.42287370")]
    for k,lower,upper in rows:
        low = at_bulk(3,left,grain,k)
        old = attainable_interval(3,(1,1),(2,2),F(1,2),k)
        outer = exact_four_test_fiber((1,1),(2,2),F(1,2),k)
        assert outer[0] < low < F(lower) < old[0] < F(upper) < old[1] < outer[1]
        print(k,lower,upper,flush=True)


if __name__ == "__main__":
    kl, ku, mu = spatial_bounds()
    assert 1.43615230 < kl <= ku < 1.43663893 and mu < 1.41796009
    print("Spatial cell",kl,ku,mu,flush=True)
    exact_sections()
