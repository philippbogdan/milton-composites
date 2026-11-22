"""Sample a finer phase texture by interpolating cubic-symmetry-equivalent rotations."""

import argparse
import itertools
import json
from pathlib import Path

import numpy as np


def cubic_symmetries():
    values = []
    for nonzero in (1, 2, 4):
        for coords in itertools.combinations(range(4), nonzero):
            for signs in itertools.product((-1, 1), repeat=nonzero):
                q = np.zeros(4)
                q[list(coords)] = signs
                values.append(q / np.linalg.norm(q))
    return np.array(values)


def right_representatives(q, symmetries):
    w = q[0]*symmetries[:, 0] - symmetries[:, 1:] @ q[1:]
    v = q[0]*symmetries[:, 1:] + symmetries[:, :1]*q[1:] + np.cross(q[1:], symmetries[:, 1:])
    return np.column_stack((w, v))


def refine(table, factor, scale=10**6):
    q = np.asarray(table, dtype=float)
    q /= np.linalg.norm(q, axis=-1, keepdims=True)
    size = len(q)
    weights = (np.arange(factor) + 0.5)/factor
    u, v = np.meshgrid(weights, weights, indexing="ij")
    interp = np.stack(((1-u)*(1-v), u*(1-v), (1-u)*v, u*v), axis=-1)
    symmetries = cubic_symmetries()
    output = np.empty((size*factor, size*factor, 4), dtype=int)
    for i in range(size):
        for j in range(size):
            base = q[i, j]
            corners = [base]
            for di, dj in ((1, 0), (0, 1), (1, 1)):
                choices = right_representatives(q[(i+di) % size, (j+dj) % size], symmetries)
                corners.append(choices[np.argmax(choices @ base)])
            fine = interp @ np.array(corners)
            fine /= np.linalg.norm(fine, axis=-1, keepdims=True)
            output[i*factor:(i+1)*factor, j*factor:(j+1)*factor] = np.rint(scale*fine).astype(int)
    return output.reshape(-1, 4).tolist()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("factor", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = json.loads(args.source.read_text())
    data = {"size": source["N"]*args.factor, "reciprocal_basis": [[1, 1, 0], [1, 0, 1]],
            "r": "/".join(map(str, source["r"])), "quaternions": refine(source["table"], args.factor)}
    args.output.write_text(json.dumps(data, separators=(",", ":")) + "\n")
