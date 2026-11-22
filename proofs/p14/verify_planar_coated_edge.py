"""Continuum edge certificate using a positive interpolation of local coating measures."""

from pathlib import Path
from fractions import Fraction as Q

import numpy as np

from verify_graded_planar_cell import jackson, pair_mean, sample, transform


Z_HALF = Q(".946568")
CORE_CROSS,CORE_EXTRA,WHOLE = map(Q,(".619618",".999691",".676781"))
FRACTION_DATA = {j:tuple(map(Q,row)) for j,row in {
    3:(".97861",".78194",".99941",".87290"), 4:(".96556",".70195",".99954",".78811"),
    5:(".947060",".61840",".99962",".68090"), 6:(".91572",".53153",".99975",".54789"),
    7:(".86272",".43486",".99978",".39639"), 8:(".76611",".32531",".99978",".23139"),
}.items()}
PROFILES = [(Q(1,2),Z_HALF,CORE_CROSS,CORE_EXTRA,WHOLE)]
PROFILES += [(Q(j,10),*row) for j,row in FRACTION_DATA.items()]


def coated_core_moment(f,all_fractions=True):
    """Attained lower bound for mean fourth energy conditioned on a core point."""
    values = []
    for a,z,cross,extra,whole in (PROFILES if all_fractions else PROFILES[:1]):
        energy = (1-a)*z
        if f <= a:
            c = f/a
            values.append(c*c*energy+2*c*(1-c)*cross+(1-c)**2*extra)
        else:
            c = (1-f)/(1-a)
            values.append(c*c*((1-c)*whole+c*a*energy)/f)
    return max(values)


def disk_direction(values):
    unit = 2**20
    scaled = values * (unit/np.maximum(abs(values),1e-200))
    a,b = np.trunc(scaled.real).astype(np.int64),np.trunc(scaled.imag).astype(np.int64)
    assert np.max(a*a+b*b) <= unit*unit
    return (a+1j*b)/unit


def coating_nodes(seed=None, *, coefficients_file=None,shape=(1024,2048)):
    if seed is None:
        with np.load(Path(__file__).with_name("planar_coated_edge.npz")) as data:
            real,imag = data["coefficients"]
        assert real.shape == (113,199) and real[56,99] == 2**41
    else:
        with np.load(coefficients_file or Path(__file__).with_name("planar_coated_fraction_cells.npz")) as data:
            real,imag = data[f"f{seed}"]
        assert real[real.shape[0]//2,real.shape[1]//2] == 0
    dx,dy = (n//2 for n in real.shape)
    nx,ny = shape
    assert real.shape == imag.shape == (2*dx+1,2*dy+1)
    assert np.array_equal(real,real[::-1,::-1]) and np.array_equal(imag,-imag[::-1,::-1])
    assert max(abs(real).max(),abs(imag).max()) <= 2**41
    coeff = (real+1j*imag)/2**42
    if seed is not None:
        coeff[dx,dy] = seed/10
    assert np.sum(abs(coeff)**2) < .9
    k,l = np.arange(-dx,dx+1),np.arange(-dy,dy+1)
    x,y = 26*k[:,None],15*l[None,:]
    symbol = ((x*x-y*y)+2j*x*y)/np.maximum(1,x*x+y*y)
    theta = sample(coeff,(k,l),(nx,ny)).real
    u = sample(coeff*symbol,(k,l),(nx,ny))
    w = sample(coeff*symbol**2,(k,l),(nx,ny))
    r = 1-theta
    margin = .00005 if seed is None else .000002
    assert theta.min() > margin and (r-abs(u)).min() > margin
    assert abs(w).max() < (1 if seed is None else 2)
    base = w+u*u/r
    fourth = base+(r-abs(u)**2/r)*disk_direction(base)
    return (dx,dy),theta,u,w,fourth


def coated_fields(elastic=False,seed=None,*,coefficients_file=None):
    (dx,dy),theta,u,w,fourth = coating_nodes(seed,coefficients_file=coefficients_file)
    nx,ny = theta.shape
    # The kernel weights interpolate the unnormalized coating measure r*mu.
    # All polynomial fields of the density and its multipliers have no aliases.
    def axis_weights(n,degree):
        order = 2*((n-degree-2)//4)
        modes = np.arange(2-order,order-1)
        assert 2*(order-2)+degree < n and order-2+degree < n
        weights = np.zeros(n)
        weights[modes%n] = jackson(order)
        return weights
    window = axis_weights(nx,dx)[:,None]*axis_weights(ny,dy)[None,:]
    def smooth(field):
        return transform(transform(field.astype(complex),-1)*window/field.size,1)
    density = smooth(theta).real
    total = smooth(fourth)
    assert abs(density).max() < 1.001 and abs(total).max() < (2 if seed is None else 3)
    if elastic:
        return density,-smooth(u),total-smooth(w)
    return density,total,smooth(disk_direction(fourth))


def coated_certificate(seed=None):
    density,total,extra = coated_fields(seed=seed)
    f = .5 if seed is None else seed/10
    z = pair_mean(density*abs(total)**2)/(f*(1-f))
    # Uniform nodal errors before smoothing are below 1e-8 per input field.
    # Convex interpolation and the Fourier error bounds in the proof give this allowance.
    assert abs(extra).max() < 1.001
    profiles = (pair_mean(density*(total*np.conj(extra)).real)/f,
                pair_mean(density*abs(extra)**2)/f,pair_mean(abs(total)**2))
    if seed is None:
        assert z-1e-5 > float(Z_HALF)
        assert all(v-1e-5 > float(bound) for v,bound in zip(profiles,(CORE_CROSS,CORE_EXTRA,WHOLE)))
        assert Z_HALF/2 < CORE_CROSS < CORE_EXTRA and 3*Z_HALF/4 > WHOLE > Z_HALF/4
    else:
        bounds = FRACTION_DATA[seed]
        assert all(v-1e-5 > float(bound) for v,bound in zip((z,*profiles),bounds))
    for a,v,b,c,d in PROFILES:
        assert (1-a)*v < b < c and (1+2*a)*(1-a)*v > d
    return z,profiles


if __name__ == "__main__":
    import sys
    seeds = list(FRACTION_DATA) if sys.argv[1:]==["--fractions"] else [None]
    for seed in seeds:
        z,profiles = coated_certificate(seed)
        print("Core fraction",.5 if seed is None else seed/10,"fourth statistic",z,"+/- 0.00001",
              "and transfer moments",profiles,flush=True)
