"""Exact-integer check of a conforming checkerboard trial space.

Choose dyadic nodal trial potentials from the stored basis. Primitive integer
triangle edges make every integrated Gram entry rational with one common
denominator. Signed integer digit products keep the large row contractions
within int64; final assembly and comparison use unbounded integers.
"""
import argparse
from fractions import Fraction
from math import inf, lcm, nextafter

import numpy as np

from cell import mesh
from fe_cert import shape_derivatives


INT_MAX = (1 << 63)-1


def absmax(values):
    return int(np.max(np.abs(values), initial=0))


def integer_gram(rows):
    """Exact rows.T @ rows; each digit dot and partial sum fits in int64."""
    count = len(rows)
    bits = (61-(count-1).bit_length())//2
    base = 1 << bits
    if count*(base-1)**2 >= 1 << 61:
        raise ArithmeticError("unsafe digit dot")
    sign = np.sign(rows)
    mag = np.abs(rows)
    digits = []
    while mag.any():
        digits.append(np.ascontiguousarray(sign*(mag % base)))
        mag //= base
    total = np.zeros((rows.shape[1], rows.shape[1]), dtype=object)
    for j, left in enumerate(digits):
        for k in range(j, len(digits)):
            dot = left.T @ digits[k]
            if j != k:
                dot = dot+dot.T
            total += dot.astype(object)*(1 << (bits*(j+k)))
    return total


def comparison_radius(num, den, centre):
    pairs = [float(x).as_integer_ratio() for x in centre.flat]
    bin_den = max(d for _,d in pairs)
    saved = np.array([n*(bin_den//d) for n,d in pairs],dtype=object).reshape(centre.shape)
    diff = np.abs(num*bin_den - saved*den)
    row_sum = max(int(diff.sum(axis=0).max()), int(diff.sum(axis=1).max()))
    return Fraction(row_sum, den*bin_den)


def certify_exact(archive, bits=44):
    levels, radial, angular = [int(archive[name]) for name in ("levels","radial","angular")]
    edge, vertices, kinds, count = mesh(levels, radial, angular, integer_edges=True)
    scale = 20*2**levels*radial*angular
    common = lcm(scale, 1 << bits)
    gcd = np.gcd.reduce(np.abs(edge).reshape(-1,4), axis=1)
    if np.any(gcd == 0):
        raise ArithmeticError("zero triangle")
    primitive = edge // gcd[:, None, None]
    if 2*absmax(primitive)**2 > INT_MAX:
        raise ArithmeticError("primitive determinant too large")
    x1,y1 = primitive[:,0].T
    x2,y2 = primitive[:,1].T
    det = x1*y2-y1*x2
    if np.any(det==0):
        raise ArithmeticError("singular triangle")
    area = np.abs(det).astype(object)*gcd.astype(object)**2
    if int(area.sum()) != 2*scale**2 or int(area[kinds==0].sum())*25 != 22*scale**2:
        raise ArithmeticError("cell areas disagree")
    det_multiple = lcm(*(int(k) for k in np.unique(np.abs(det))))
    basis = archive["basis"]
    rank = basis.shape[1]
    if (basis.shape[0] != count+1 or np.any(basis[-2:,:-2])
            or np.any(basis[:-2,-2:]) or not np.array_equal(basis[-2:,-2:],np.eye(2))):
        raise ValueError("unrecognized constrained basis")
    values = np.rint(np.ldexp(basis[:-2,:-2], bits))
    if not np.isfinite(values).all() or np.max(np.abs(values)) >= 2**53:
        raise ArithmeticError("nodal rounding outside safe range")
    nodal = np.zeros((count,rank-2),dtype=np.int64)
    multiplier = common//(1 << bits)
    if int(np.max(np.abs(values)))*multiplier >= INT_MAX//2:
        raise ArithmeticError("nodal integer too large")
    nodal[1:] = values.astype(np.int64)*multiplier
    local = nodal[vertices]-nodal[vertices[:,:1]]
    mean_col = np.array([3*int(g)*int(d)*(common//scale) for g,d in zip(gcd,det)],
                        dtype=np.int64)
    rows = []
    for deriv in shape_derivatives():
        if 2*absmax(primitive)*absmax(deriv) > INT_MAX:
            raise ArithmeticError("stencil too large")
        gx = y2[:,None]*deriv[:,0]-y1[:,None]*deriv[:,1]
        gy = x1[:,None]*deriv[:,1]-x2[:,None]*deriv[:,0]
        if 6*max(absmax(gx),absmax(gy))*absmax(local)>INT_MAX:
            raise ArithmeticError("refine the nodal integer representation")
        row = np.zeros((len(edge),2*rank), dtype=np.int64)
        row[:,:rank-2] = np.einsum("tj,tjk->tk",gx,local,optimize=False)
        row[:,rank:2*rank-2] = np.einsum("tj,tjk->tk",gy,local,optimize=False)
        row[:,rank-2] = row[:,2*rank-1] = mean_col
        rows.append(row)
    rows = np.concatenate(rows)
    kinds = np.tile(kinds,3); abs_det = np.tile(np.abs(det),3)
    den = 54*common**2*det_multiple
    radii = []
    reference = np.zeros((rank,rank),dtype=object)
    for phase in range(2):
        full = np.zeros((2*rank,2*rank),dtype=object)
        for d in np.unique(abs_det[kinds==phase]):
            selected = (abs_det==d) & (kinds==phase)
            full += integer_gram(rows[selected])*(det_multiple//int(d))
        xx = full[:rank,:rank]
        xy = full[:rank,rank:]+full[rank:,:rank]
        yy = full[rank:,rank:]
        reference += xx+yy
        elementary = (np.array([[1,0],[0,0]]), np.array([[0,1],[1,0]]),
                      np.array([[0,0],[0,1]]))
        for j, block in enumerate((xx,xy,yy)):
            if not np.array_equal(25*block[-2:,-2:],
                                  (11 if phase==0 else 14)*den*elementary[j].astype(object)):
                raise ArithmeticError("incorrect phase mean-field block")
            radii.append(comparison_radius(block,den,archive["coeff"][3*phase+j]))
    if np.any(reference[-2:,:-2]) or not np.array_equal(reference[-2:,-2:], den*np.eye(2,dtype=object)):
        raise ArithmeticError("trial fluctuations have nonzero mean")
    floor = Fraction(int((2*reference.diagonal()-np.abs(reference).sum(axis=1)).min()),den)
    if floor <= 0:
        raise ArithmeticError("reference Gram is too far from identity")
    error = sum(radii)
    relative = 10*error/floor
    if relative >= 1:
        raise ArithmeticError("coefficient discrepancy too large")
    def up(z):
        return nextafter(float(z),inf)
    return dict(nodal_bits=bits, triangles=len(edge), primitive_determinant_lcm=det_multiple,
                reference_lower=nextafter(float(floor),-inf), coefficient_radius=up(error),
                effective_error=up(relative/(1-relative)), radii=[up(t) for t in radii])


if __name__=="__main__":
    import json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("model")
    p.add_argument("--bits",type=int,default=44)
    a=p.parse_args()
    print(json.dumps(certify_exact(np.load(a.model),a.bits),indent=2))
