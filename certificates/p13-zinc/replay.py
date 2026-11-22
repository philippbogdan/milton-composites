"""Replay the published exact-bulk proof using its four trees and two fixed translations."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from inner import GRID, ROOT, anchors, ordered_mix, read_trees
from measurements import read_problem
from exclusions import DEFAULT_TEMPLATES, DEV, HYDRO, METRIC, SCALE, Template, psd, raw
from energy_bounds import WORDS, integer_matrix, inverse


def replay(cert, directory=ROOT/"certificates"):
    box, band = read_problem(cert)
    if band[0] != band[1] or any(a!=b for a,b in box):
        raise ValueError("a fixed certificate needs exact stiffnesses and bulk")
    c = tuple(a for a,_ in box)
    k = band[0]
    tree_path = directory/cert["tree_file"] if "tree_file" in cert else ROOT/"certificates/inner.json"
    all_trees = read_trees(tree_path)
    pairs = cert["tree_pairs"]
    ids = sorted({i for pair in pairs.values() for i in pair})
    if any(type(i) is not int or not 0 <= i < len(all_trees) for i in ids):
        raise ValueError("invalid tree index")
    pts = dict(zip(ids, anchors(c, [all_trees[i] for i in ids], include_hill=False,
                                matrix_grid=cert.get("matrix_grid",GRID),root_digits=cert.get("root_digits",9))))
    inside = {}
    for key in ("minimum", "maximum"):
        i, j = pairs[key]
        mix = ordered_mix(pts[i], pts[j], k, k)
        if mix is None:
            raise ValueError("tree pair cannot bracket this bulk")
        inside[key] = mix[1] if key=="minimum" else mix[0]

    pack = json.loads(DEFAULT_TEMPLATES.read_text())
    if tuple(pack["words"])!=WORDS or F(pack["scale_GPa"])!=SCALE:
        raise ValueError("unexpected translation basis or units")
    coefficients = {(r["source"],r["eps"],r["eta"]):r["coefficients"] for r in pack["templates"]}
    a = raw(c)
    mat = {1:a, -1:METRIC@inverse(a)@METRIC}
    outside = {}
    for row in cert["translations"]:
        eps, eta, mult = row["eps"], row["eta"], F(row["multiplier"])
        co = row["coefficients"] if "coefficients" in row else coefficients[row["source"],eps,eta]
        t = Template(eps,eta,[mult*F(x) for x in co])
        n, d = integer_matrix(np.kron(mat[eps],HYDRO)+np.kron(mat[eta],DEV))
        if not psd(t.den*n-d*t.num):
            raise ValueError("fixed translation failed its material test")
        q00, q01, q11 = t.q
        delta = (3*k/SCALE)**eps - q00
        if delta <= 0:
            raise ValueError("singular macro comparison in this certificate")
        y = (q11+q01*q01/delta)/5
        if y <= 0:
            raise ValueError("non-positive shear floor")
        outside[eta] = SCALE*(y if eta==1 else 1/y)/2
    exact = {"minimum":(outside[1],inside["minimum"]), "maximum":(inside["maximum"],outside[-1])}
    for key, (a,b) in exact.items():
        lo, hi = map(F,cert["brackets"][key])
        if not lo <= a <= b <= hi:
            raise ValueError(f"claimed {key} bounds failed their exact comparison")
    return cert["brackets"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",nargs="?",type=Path)
    p.add_argument("--refined",action="store_true",help="use the fixed 1024-grain proof")
    args = p.parse_args()
    path = args.certificate or ROOT/"certificates"/("zinc66_deep.json" if args.refined else "zinc66.json")
    print(json.dumps(replay(json.loads(path.read_text()),path.resolve().parent),indent=2))
