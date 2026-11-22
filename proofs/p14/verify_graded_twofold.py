"""Conforming Fourier energy bounds for three ordinary-contrast planar cells."""

from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from verify_graded_planar_cell import pair_mean, transform, twiddles


def frequencies(n):
    k = np.arange(n)
    return np.where(2*k < n, k, k-n)


def wave_normal(nx, ny):
    x, y = 26*frequencies(nx)[:, None], 15*frequencies(ny)[None, :]
    den = np.maximum(1, x*x+y*y)
    return np.stack((np.ones_like(den), -(x*x-y*y)/den, -2*x*y/den))


def project(a, normal, strain):
    longitudinal = normal*np.sum(normal*a, axis=0)/2
    out = a-longitudinal if strain else longitudinal
    out[:, 0, 0] = out[:, a.shape[1]//2, :] = out[:, :, a.shape[2]//2] = 0
    return out


def cell_data(label, strain):
    with np.load(Path(__file__).with_name("graded_twofold_cells.npz")) as data:
        density, quadrant, t = [data[label+"_"+key].astype(np.int64)
                                for key in ("density","quadrant","tangent")]
    assert density.shape == quadrant.shape == t.shape == (128, 256)
    assert np.all((0 <= density) & (density <= 4096)) and density.mean() == 2048
    assert np.all((0 <= quadrant) & (quadrant < 4)) and np.max(abs(t)) <= 415
    q = np.array([1, 1j, -1, -1j])[quadrant]*((1000000-t*t)+2000j*t)/(1000000+t*t)
    th = density/4096
    harmonic, arithmetic = 2/(2-th), 1+th
    if not strain:
        harmonic, arithmetic = 1/harmonic, 1/arithmetic
    p = np.stack((np.ones_like(th), -q.real, -q.imag))
    return harmonic, (arithmetic-harmonic)/2, p


def propose(tensor, shape, strain, contrast=2):
    """Galerkin iteration proposes real nodal values. Admissibility is imposed later."""
    nx, ny = shape
    quad = tensor[0,0].shape
    grid = np.ix_(frequencies(nx) % quad[0],frequencies(ny) % quad[1])
    scale = (1+contrast)/2 if strain else (1+1/contrast)/2
    normal = wave_normal(nx,ny)
    for load in range(3):
        coeff = np.zeros(normal.shape,dtype=complex)
        coeff[load,0,0] = 1
        for _ in range(9 if contrast==2 else 28):
            sample = np.zeros((3,*quad),dtype=complex)
            sample[:,grid[0],grid[1]] = coeff
            field = np.fft.ifft2(sample).real*np.prod(quad)
            source = np.stack([sum(tensor[min(i,j),max(i,j)]*field[j] for j in range(3))
                               for i in range(3)])/scale-field
            coeff = -project(np.fft.fft2(source)[:,grid[0],grid[1]]/np.prod(quad),
                             normal,strain)
            coeff[load,0,0] = 1
        field = np.fft.ifft2(coeff).real*(nx*ny)
        assert np.max(abs(field)) < (8 if contrast==2 else 32)
        yield np.rint(field*(2**30))/(2**30)


@lru_cache(maxsize=None)
def sinc_window(n, period):
    k = frequencies(n)
    i = k % (2*period)
    sine = twiddles(2*period,1).imag[i % period]*np.where(i < period, 1, -1)
    return np.where(k == 0, 1., sine*period/(3.141592653589793*np.where(k == 0, 1, k)))


def pixel_projection(pixels, shape):
    nx, ny = pixels.shape
    k, l = [frequencies(n) for n in shape]
    ck = transform(pixels.astype(complex),-1)/pixels.size
    window = sinc_window(shape[0],nx)[:, None]*sinc_window(shape[1],ny)[None, :]
    coeff = ck[np.ix_(k % nx,l % ny)]*window
    coeff[shape[0]//2, :] = coeff[:, shape[1]//2] = 0
    return transform(coeff,1).real


def original_pixels(label, strain):
    base, contrast, p = cell_data(label,strain)
    return {(i,j):(base if i == j else 0) + contrast*p[i]*p[j]
            for i in range(3) for j in range(i,3)}


def conforming_bounds(pixel_tensor, refinement, allowance, contrast=2):
    """Enclose an isotropic aggregate of a 128 by 256 rectangular tensor cell."""
    fine = (128*refinement,256*refinement)
    quad = (2*fine[0],2*fine[1])
    k, l = (frequencies(n) for n in fine)
    locations = np.ix_(k%quad[0],l%quad[1])
    normal = wave_normal(*fine)
    bounds = []
    for strain in (True,False):
        coeffs = {ij:pixel_projection(pixel,quad)
                  for ij,pixel in pixel_tensor(strain).items()}
        assert max(np.max(abs(c)) for c in coeffs.values()) < 2*contrast
        tests = []
        for load, proposed in enumerate(propose(coeffs,fine,strain,contrast)):
            coeff = np.stack([transform(a.astype(complex),-1)/a.size for a in proposed])
            coeff = project(coeff,normal,strain)
            coeff[load,0,0] = 1
            field = []
            for v in coeff:
                full = np.zeros(quad,dtype=complex)
                full[locations] = v
                field.append(transform(full,1).real)
            assert max(np.max(abs(a)) for a in field) < (8 if contrast==2 else 32)
            energy = sum((1 if i == j else 2)*g*field[i]*field[j]
                         for (i,j),g in coeffs.items())
            tests.append(pair_mean(energy)+allowance)
        bounds.append((tests[0],(tests[1]+tests[2])/2))
    upper, inverse = bounds
    return (1/inverse[0],upper[0]),(1/inverse[1],upper[1])


def energy_bounds(label, refinement=2):
    return conforming_bounds(lambda strain: original_pixels(label,strain),refinement,1e-7)


BOXES = {
    "upper": ("1.40134351","1.40138201","1.36919198","1.36922861",4),
    "middle": ("1.41613227","1.41625257","1.37796327","1.37807519",2),
    "lower": ("1.42602540","1.42612178","1.37421044","1.37430134",4),
}


def exact_sections():
    from finite_staircase_sections import at_bulk
    left = F(7,5), F(15,11)
    right = F(10,7), F(18,13)
    a,b,c = ([F(z) for z in BOXES[label][:4]] for label in ("upper","middle","lower"))
    sections = [(F(981,700),"1.36422375","1.36921926"),
                (F(99,70),"1.36949990","1.37679669"),
                (F(713,500),"1.37429097","1.38322770")]
    for k, floor, ceiling in sections:
        low = at_bulk(2,left,(c[0],c[3]),k)
        high = at_bulk(2,right,(a[1],a[2]),k)
        assert a[1] <= k <= c[0]
        if k < b[0]:
            weight = (k-a[1])/(b[1]-a[1])
            high = max(high,1/((1-weight)/a[2]+weight/b[2]))
        else:
            assert k >= b[1]
            high = max(high,at_bulk(2,right,(b[1],b[2]),k))
        assert low < F(floor) < F(ceiling) < high


if __name__ == "__main__":
    for name, box in BOXES.items():
        (kl,ku),(ml,mu) = energy_bounds(name,box[-1])
        assert float(box[0]) < kl <= ku < float(box[1])
        assert float(box[2]) < ml <= mu < float(box[3])
        print(name,(kl,ku),(ml,mu),flush=True)
    exact_sections()
