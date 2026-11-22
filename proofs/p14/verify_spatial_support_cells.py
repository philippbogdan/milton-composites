"""Continuum angular energies of spatial cells with several coating normals per node."""

from pathlib import Path

import numpy as np

from verify_graded_planar_cell import jackson, pair_mean
from verify_graded_twofold import sinc_window
from verify_spatial_graded_angles import harmonics, transform3


UNIT = 2**18

POPULATION_BOXES = {
    "first": (.03298,.03301,.73464,.73467),
    "near": (.01813,.01816,.71891,.71894),
    "middle": (.11049,.11052,.79617,.79620),
    "refined": (.16634,.16637,.82641,.82644),
    "central": (.19586,.19589,.83827,.83830),
    "broad": (.28749,.28752,.85473,.85476),
}

# The original 64-grid proposals are preserved in Fable's jointly submitted files.
FINE_PROPOSALS = {
    "0.3": ("24b1888c91df7667db9e0deb7938bea9d718b06ca639cc69e167d21ad9946039",
            (.29647,.29650,.87865,.87868)),
    "0.6": ("0849eba8e23d24bb34e9bbc1db055de12c437d63258a68ea444ee4086391e446",
            (.14597,.14600,.83644,.83647)),
    "1": ("fb97bccd127c54140f04b977904f313b40e6926b043130d2f227ee7691c45cf5",
          (.06603,.06606,.78162,.78165)),
    "2": ("2bd13dda64a34f4f84718a31db206d0db7a848fa461d3c07d712770a1da52140",
          (.03015,.03019,.73616,.73619)),
}

# These proposals optimize the continuum functional at the indicated degree.
# Centers are rounded to eight decimals. The continuum allowance is separate.
CONTINUUM_PROPOSALS = {
    "cont64d62_lam0.3": ("41602c04390cc4bf57ecbdc1b2622bf9ad5e8082e7623690aadad42b30b81bd2",
                         {62: (.29280936,.90734314)}),
    "cont64d62_lam0.6": ("75e8a1d4be6e7766bcb250910fa98ac463cff136a42223483e2195b0fc4bdd8a",
                         {62: (.13405345,.85002289)}),
    "cont64_lam0.15": ("5464e2493dc28fd0b73c568b6acbc5dc41874c4c340ee1194a0ebecc8e4fcc39",
                       {30: (.33192267,.90071255)}),
    "cont64_lam0.3": ("0ef6b0c9dea712abe379728542f390ac22cc4cac49948d071bff17eb2a5acf88",
                      {30: (.27352991,.88917642), 62: (.26336363,.88804965)}),
    "cont64_lam0.6": ("07b254ac1cd6549fd83e47df98cf12d348d10d2a05da2879ab96b049ca46f66c",
                      {30: (.12832445,.83529173), 62: (.11632901,.82776289)}),
    "cont64_lam1": ("8871e5f5ad5939df9f3efa1caacd4d1cfa16b3c22931e31d282525948e5ab856",
                    {30: (.05464567,.77989507), 62: (.04848520,.77377431)}),
    "cont64_lam2": ("82a6ff74d837d9b6d5c3e3324156980bb519d454e87b42cb403942a3e41d157b",
                    {30: (.02138349,.73568180)}),
    "cont64_lam4": ("06c23cedd6e32ec7c839ee9ab96a6d2489b3673d40ffcd60daa2c36a5e5e56f2",
                    {30: (.01150312,.71004320)}),
    "int64_bcc_lam0.3": (FINE_PROPOSALS["0.3"][0], {62: (.29620570,.90210828)}),
    "int64_bcc_lam0.6": (FINE_PROPOSALS["0.6"][0], {62: (.13835988,.84922914)}),
}


def quantize(source):
    """Choose legal dyadic nodal fractions and weights with exact prescribed mass."""
    with np.load(source) as data:
        theta = np.clip(data["theta"].astype(float),0,1)
        prefix = "raw_" if "raw_normals" in data else ""
        atoms = data[prefix+"normals"].astype(float)
        weight = np.maximum(data[prefix+"weights"].astype(float),0)
    assert theta.shape in ((32,)*3,(64,)*3) and atoms.shape == weight.shape+(3,)
    mean = theta.mean()
    theta = 1-(1-theta)*(.5/(1-mean)) if mean<.5 else theta*(.5/mean)
    density = np.rint(theta*UNIT).astype(np.int32)
    diff = int(UNIT*theta.size//2-density.sum())
    if diff:
        step = 1 if diff>0 else -1
        choices = np.flatnonzero(density.ravel()<UNIT if diff>0 else density.ravel()>0)
        priority = step*(theta.ravel()[choices]*UNIT-density.ravel()[choices])
        assert abs(diff)<=len(choices)
        density.ravel()[choices[np.argsort(priority)[-abs(diff):]]] += step
    norm = np.sqrt(np.sum(atoms*atoms,axis=-1,keepdims=True))
    atoms = np.rint(UNIT*atoms/np.maximum(norm,1e-30)).astype(np.int32)
    atoms[(norm[...,0]==0)] = (UNIT,0,0)
    weight[...,0] += weight.sum(axis=-1)==0
    mass = np.floor(UNIT*weight/weight.sum(axis=-1,keepdims=True)).astype(np.int32)
    largest = np.argmax(weight,axis=-1)[...,None]
    np.put_along_axis(mass,largest,
        np.take_along_axis(mass,largest,axis=-1)+UNIT-mass.sum(axis=-1,keepdims=True),axis=-1)
    return density,atoms,mass


def evaluate(density,atoms,mass,degree=30,kernel="nodal",checked=True,populations=False):
    n = density.shape[0]
    assert n in (32,64) and density.shape == (n,)*3 and atoms.shape[:-1] == mass.shape
    assert mass.shape[:3] == density.shape and atoms.shape[-1] == 3
    assert density.min()>=0 and density.max()<=UNIT and density.sum()==density.size*UNIT//2
    assert mass.min()>=0 and np.all(mass.sum(axis=-1)==UNIT)
    lengths = np.sqrt(np.sum(atoms.astype(np.int64)**2,axis=-1))
    assert lengths.min()>UNIT-2 and lengths.max()<UNIT+2
    direction = np.moveaxis(atoms/lengths[...,None],-1,0)
    theta = density/UNIT
    prob = mass/UNIT
    k = np.arange(-degree,degree+1)
    wave = np.stack(np.meshgrid(k,k,k,indexing="ij"))
    length = np.sqrt(np.sum(wave*wave,axis=0))
    wave = wave/np.maximum(length,1)
    product_degree = (4 if populations else 3)*degree
    size = 1<<product_degree.bit_length()
    assert degree%2==0 and product_degree<size
    weights = jackson(degree+2)
    if kernel == "nodal":
        assert degree<n
    elif kernel == "voxel":
        weights *= sinc_window(size,n)[k%size]
    else:
        raise ValueError("Unknown interpolation kernel")
    window = weights[:,None,None]*weights[None,:,None]*weights[None,None,:]
    coarse,fine = np.ix_(k%n,k%n,k%n),np.ix_(k%size,k%size,k%size)
    def coeff(values):
        fourier = transform3(values.astype(complex),-1) if checked else np.fft.fftn(values)
        return fourier[coarse]*window/values.size
    def sample(c):
        values = np.zeros((size,)*3,dtype=complex)
        values[fine] = c
        if checked:
            return transform3(values,1).real
        return np.fft.ifftn(values).real*values.size
    th = coeff(theta)
    local = sample(th)
    assert local.min() > -1e-8 and local.max() < 1.00000001
    stats = []
    for order in (2,4):
        squared = np.zeros_like(local)
        second = np.zeros_like(theta)
        for symbol,normal in zip(harmonics(wave,order),harmonics(direction,order)):
            symbol[length==0] = 0
            moment = np.sum(prob*normal,axis=-1)
            if populations:
                field = sample(th*symbol)
                average = sample(coeff(moment))
                assert abs(field).max()<4 and abs(average).max()<1.000001
                squared += field**2+2*(1-local)*field*average
                second += moment**2
            else:
                core_field = sample(th*symbol+coeff((1-theta)*moment))
                assert abs(core_field).max() < 4
                squared += core_field**2
        if populations:
            squared += (1-local)**2*sample(coeff(second))
        stats.append(4*pair_mean(local*squared))
    return stats


def load(label,file="spatial_support_cells.npz"):
    with np.load(Path(__file__).with_name(file)) as data:
        return tuple(data[label+"_"+key] for key in ("density","atoms","mass"))


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("label",nargs="?")
    parser.add_argument("--degree",type=int,default=30)
    parser.add_argument("--kernel",choices=("nodal","voxel"),default="nodal")
    parser.add_argument("--populations",action="store_true")
    parser.add_argument("--fine-proposals",type=Path,
                        help="Directory of the 64-grid BCC proposals, indexed by support weight")
    parser.add_argument("--proposal",type=Path,help="One archived 64-grid proposal by filename")
    args = parser.parse_args()
    center = box = None
    if args.proposal is not None:
        from hashlib import file_digest
        if args.label or args.fine_proposals or args.proposal.stem not in CONTINUUM_PROPOSALS:
            parser.error("Supply one registered proposal file with --proposal")
        digest,centers = CONTINUUM_PROPOSALS[args.proposal.stem]
        with args.proposal.open("rb") as stream:
            assert file_digest(stream,"sha256").hexdigest()==digest
        center = centers.get(args.degree)
        data = quantize(args.proposal)
    elif args.label is None:
        parser.error("A stored cell label or --proposal is required")
    elif args.fine_proposals is None:
        data = load(args.label)
        box = POPULATION_BOXES.get(args.label)
    else:
        from hashlib import file_digest
        if args.label not in FINE_PROPOSALS:
            parser.error("Available fine-grid support weights are 0.3, 0.6, 1 and 2")
        digest,box = FINE_PROPOSALS[args.label]
        source = args.fine_proposals/("int64_bcc_lam"+args.label+".npz")
        with source.open("rb") as stream:
            assert file_digest(stream,"sha256").hexdigest()==digest
        data = quantize(source)
    z,y = evaluate(*data,degree=args.degree,kernel=args.kernel,populations=args.populations)
    if args.populations and args.kernel=="nodal" and args.degree==30 and box:
        x0,x1,y0,y1 = box
        assert x0<z-1e-5<z+1e-5<x1 and y0<y-1e-5<y+1e-5<y1
    if args.populations and args.kernel=="nodal" and center:
        assert max(abs(z-center[0]),abs(y-center[1]))<1e-8
    print((z,y),"+/- 0.00001")
