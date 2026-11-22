"""Produce compatible Fourier trials for the cubic benchmark on a planar texture."""

import argparse
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "certs"))
from elas import D6, KB
from verify_so2_trees import quat_rot


def make_trial(data, cutoff, denominator=10**10):
    size = data["size"]
    basis = np.array(data["reciprocal_basis"])
    assert len(basis) == 2 and "site_map" not in data and 2*cutoff <= size
    rotations = np.array([quat_rot(q) for q in data["quaternions"]], dtype=float)
    axes = np.einsum("Iij,pia,pja->paI", KB, rotations, rotations)
    marker = np.einsum("paI,paJ->pIJ", axes, axes).reshape(size, size, 6, 6)
    coeff = np.fft.fftn(marker, axes=(0, 1)) / size**2

    # Exact Fourier support needed for the bilinear form on strains of radius cutoff.
    length = 4*cutoff+1
    freq = np.rint(np.fft.fftfreq(length)*length).astype(int)
    phase = np.stack(np.meshgrid(freq, freq, indexing="ij"), axis=-1)
    normal = phase @ basis
    normal = normal / np.maximum(1, np.linalg.norm(normal, axis=-1))[..., None]
    transverse = np.eye(3)-normal[..., None]*normal[..., None, :]
    keep = np.max(abs(phase), axis=-1) <= cutoff
    keep[0, 0] = False
    projection = (np.eye(6) - np.einsum("Iij,...ik,...jl,Jkl->...IJ", KB, transverse, transverse,
                                         KB, optimize=True)) * keep[..., None, None]
    stiffness = 0.5 * coeff[phase[..., 0] % size, phase[..., 1] % size]
    stiffness *= np.prod(np.sinc(phase/size), axis=-1)[..., None, None]
    stiffness[0, 0] += 0.5*np.eye(6)
    cell = (np.fft.ifftn(stiffness, axes=(0, 1))*length**2).real
    strain = np.zeros_like(stiffness)
    strain[0, 0] = D6
    for _ in range(30):
        physical = (np.fft.ifftn(strain, axes=(0, 1))*length**2).real
        stress = np.fft.fftn(cell @ physical, axes=(0, 1))/length**2
        residual = projection @ stress
        if np.linalg.norm(residual.ravel()) < 1e-12:
            break
        strain -= residual/0.75
    estimate = (np.conj(strain)*stress).sum().real/10

    modes = []
    for i in range(cutoff+1):
        for j in range(-cutoff, cutoff+1):
            if i == 0 and j <= 0:
                continue
            n = np.array([i, j]) @ basis
            norm2 = n @ n
            e = np.einsum("Iab,IT->Tab", KB, strain[i % length, j % length])
            e[3:] /= np.sqrt(2)  # rational off-diagonal means, with multiplicity two
            potential = (2*(e @ n) - np.einsum("i,Aij,j->A", n, e, n)[:, None]*n/norm2)/norm2
            packed = np.stack((potential.real, potential.imag), axis=-1)
            modes.append([i, j, np.rint(denominator*packed).astype(int).ravel().tolist()])
    result = {"frequency_radius": cutoff, "potential_denominator": denominator, "modes": modes}
    return result, estimate


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("texture", type=Path)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.texture.read_text())
    result, estimate = make_trial(data, args.cutoff)
    result["texture"] = args.texture.name
    args.output.write_text(json.dumps(result, separators=(",", ":"))+"\n")
    print(f"Numerical trial shear upper estimate {estimate:.12f}")
