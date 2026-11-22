"""Exact enclosures of the strain-only quadratic shear optima for the two examples in (62)."""

import math
import sys
from pathlib import Path

import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from energy_bounds import DEVIATORIC_WORDS, RAW, doubled_forms, positive_integer, product_fields
from scripts.exactforms import mean_D
from translation_gap import example_crystals


# Multipliers of the seven doubled contractions in DEVIATORIC_WORDS.
DENOMINATOR = 10**14
BARRIER = sp.Rational(1, 5**13)
NUMERATORS = {
    "repeated": [13291192442781, -37566296299430, 6274959763607, 2097222868195,
                 -6283295414993, 37794088765241, -11941166334204],
    "simple": [58009216379439, -45816093498724, 28908437352398, -33637444573868,
               -28816350123735, 46572563771713, -21151053991171],
}


def positive(matrix):
    """Clear one positive denominator before exact fraction-free elimination."""
    scale = math.lcm(*(int(v.q) for v in matrix))
    return positive_integer([[int(v*scale) for v in row] for row in matrix.tolist()])


def trace_product(a, b):
    return sum(v*b[j, i] for (i, j), v in a.todok().items())


def enclose(material, numerators):
    # The raw shear basis has norm sqrt(2); the two sample crystals have
    # zero normal/shear coupling, so the raw material is rational exactly.
    assert not np.any(material[:3, 3:]) and not np.any(material[3:, :3])
    raw = material.copy()
    raw[3:, 3:] *= 2
    dev = np.array([RAW[0]-RAW[2], RAW[1]-RAW[2], *RAW[3:]])
    gram = np.einsum('pij,qij->pq', dev, dev)
    cost = sp.Matrix(np.kron(raw, gram).tolist())
    forms = [sp.Matrix(m.tolist()) for m in doubled_forms(product_fields(RAW, dev), DEVIATORIC_WORDS)]
    active = [5*i+j for i in (2, 3, 4) for j in range(5)]
    waves = [b.extract(active, active) for b in forms]
    mean = sp.Matrix(mean_D())
    objective = sp.Matrix([(mean.T*b*mean)[0] for b in forms])
    y = sp.Matrix(numerators)/DENOMINATOR
    material_slack = cost-sum((v*b for v, b in zip(y, forms)), sp.zeros(30))
    wave_slack = sum((v*b for v, b in zip(y, waves)), sp.zeros(15))
    assert positive(material_slack) and positive(wave_slack)
    lower = objective.dot(y)/10

    # The rational 8-by-8 test below gives the dual upper error in (61c).
    a = material_slack.inv(method='DM')
    w = wave_slack.inv(method='DM')
    material_products = [a*b for b in forms]
    wave_products = [w*b for b in waves]
    gradient = sp.Matrix([u.trace()-v.trace() for u, v in zip(material_products, wave_products)])
    residual = objective/BARRIER-gradient
    hessian = sp.Matrix(7, 7, lambda i, j:
                        trace_product(material_products[i], material_products[j])
                        + trace_product(wave_products[i], wave_products[j]))
    augmented = hessian.row_join(residual).col_join(residual.T.row_join(sp.ones(1, 1)))
    assert positive(augmented)
    return lower, lower+52*BARRIER/10


if __name__ == '__main__':
    for name, crystal in example_crystals().items():
        lo, hi = enclose(crystal, NUMERATORS[name])
        print(f"{name}: {lo} <= quadratic minimum shear bound <= {hi}")
        print(f"  outward enclosure [{math.floor(lo*10**9)}, {math.ceil(hi*10**9)}] / 10^9")
