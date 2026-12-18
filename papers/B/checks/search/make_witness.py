"""Turn the best tree found at each t (and b = 1e-4, 1e-3) into an exact rational witness for item 59 of ../run.sh.

Normals are replaced by nearby exact rational unit vectors (inverse stereographic images of rational points
with denominators up to 10^9), shares by nearby rationals, and the fraction is made exactly 1 - b by the
top layer. The exact B of the rational tree is stored with it. Writes ../witnesses.json.

usage: make_witness.py OUTDIR
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from gmpy2 import mpq  # noqa: E402

import lam  # noqa: E402
from search import TS, spec_to_tree  # noqa: E402

DEN = 10 ** 9


def rat_unit(n):
    x, y, z = (float(v) for v in n)
    s = -1 if z < 0 else 1                     # project from the pole away from n
    u = Fraction(x / (1 + s * z)).limit_denominator(DEN)
    v = Fraction(y / (1 + s * z)).limit_denominator(DEN)
    d = 1 + u * u + v * v
    return (mpq(2 * u / d), mpq(2 * v / d), mpq(s * (1 - u * u - v * v) / d))


def rationalise(T):
    if lam.is_leaf(T):
        return T
    n, th, A, B = T
    return (rat_unit(n), mpq(Fraction(float(th)).limit_denominator(10 ** 15)), rationalise(A), rationalise(B))


def to_json(T):
    if lam.is_leaf(T):
        return T
    n, th, A, B = T
    return {"n": [str(v) for v in n], "share": str(th), "first": to_json(A), "second": to_json(B)}


def main(outdir):
    out = []
    for b in (1e-3, 1e-4):
        for t in TS:
            with open(os.path.join(outdir, f"case_b{b:g}_t{t:g}.json")) as fh:
                e = json.load(fh)["best"]
            nodes = [tuple(nd) for nd in e["nodes"]]
            x = np.array(e["x"])
            T = spec_to_tree(nodes, x)
            fixn = x[-3:] / np.linalg.norm(x[-3:])
            bq, tq = mpq(1, round(1 / b)), mpq(round(100 * t), 100)
            Tq = lam.fix_fraction(rationalise(T), bq, rat_unit(fixn))
            assert lam.volume_fraction(Tq) == 1 - bq
            Bq = lam.tree_B(Tq, bq, tq)
            L = (3 * tq - 1) * (1 - 2 * tq)
            out.append({"b": str(bq), "t": str(tq), "B": str(Bq), "B_float": float(Bq), "L_minus_B": float(L - Bq),
                        "tree": to_json(Tq)})
            print(f"witness b={b:g} t={t:g}: exact B = {float(Bq):.10f}, L - B = {float(L - Bq):.4e}")
    with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "witnesses.json"), "w") as fh:
        json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
