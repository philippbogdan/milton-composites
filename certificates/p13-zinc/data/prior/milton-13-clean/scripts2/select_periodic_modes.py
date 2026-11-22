"""Select Fourier modes numerically for the separate exact periodic verifier."""

import argparse
import heapq
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "certs"))
from verify_so2_trees import quat_rot
from verify_cubic_periodic import grid_residues


def select(data, alias_radius, residue_count, mode_count):
    size = data["size"]
    basis = np.array(data["reciprocal_basis"], dtype=float)
    dim = len(basis)
    site_map = data.get("site_map", np.eye(dim, dtype=int).tolist())
    table_dim = len(site_map)
    r = float(Fraction(data["r"]))
    rotations = np.array([quat_rot(q) for q in data["quaternions"]], dtype=float)
    markers = np.einsum("via,vja,vka,vla->vijkl", rotations, rotations, rotations, rotations)
    field = markers.reshape((size,)*table_dim + (3,)*4)
    coeff = np.fft.fftn(field, axes=tuple(range(table_dim))).reshape(-1, 3, 3, 3, 3) / size**table_dim
    grid = list(grid_residues(site_map, size))
    powers = np.sum(abs(coeff)**2, axis=(1, 2, 3, 4))
    powers[0] = 0
    residues = np.argsort(-powers)[:residue_count]
    best = []
    for idx in residues:
        if powers[idx] < 1e-16:
            break
        center = np.array(grid[idx])
        center = np.where(2*center >= size, center-size, center)
        ranges = [range(-alias_radius, alias_radius+1) if j else (0,) for j in center]
        modes = center + size*np.array(list(itertools.product(*ranges)), dtype=int)
        first_index = np.argmax(modes != 0, axis=1)
        modes = modes[modes[np.arange(len(modes)), first_index] > 0]
        if not len(modes):
            continue
        normal = modes @ basis
        normal /= np.linalg.norm(normal, axis=1)[:, None]
        first = np.einsum("ijkl,mj->mikl", coeff[idx], normal)
        second = np.einsum("mikl,mi->mkl", first, normal)
        q = 2*np.sum(abs(first)**2, axis=(1, 2, 3)) + (3*r-2)*np.sum(abs(second)**2, axis=(1, 2))
        energy = (5/3) * q * np.prod(np.sinc(modes/size), axis=1)**2
        for i in np.argsort(-energy)[:mode_count]:
            value = float(energy[i])
            if len(best) == mode_count and value <= best[0][0]:
                break
            item = (value, tuple(int(j) for j in modes[i]))
            if len(best) < mode_count:
                heapq.heappush(best, item)
            else:
                heapq.heapreplace(best, item)
    return sorted(best, reverse=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--alias-radius", type=int, default=6)
    parser.add_argument("--residues", type=int, default=512)
    parser.add_argument("--modes", type=int, default=1000)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    modes = select(data, args.alias_radius, args.residues, args.modes)
    data["positive_modes"] = [v for _, v in modes]
    args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    for n in sorted(set(min(len(modes), n) for n in (32, 100, 300, 1000, len(modes)))):
        print(f"top {n} pairs, numerical gamma contribution {sum(a for a, _ in modes[:n]):.12f}")
