"""Direct tensor checks for the fixed-h continuation in RECURSION.md.

Supply rational seed fraction F, seed pole K and a positive step count.
--tree exports the final isotropic geometry instead of printing a summary.
"""

import argparse
import json
from fractions import Fraction as F

from sympy import QQ

from verify_band import Stack, check_tensor, exchange, geometry, tree_json


def recursive_tree(f_seed, k, steps):
    h = f_seed + 3*k - 1
    t = 1-h
    if not F(1, 2) < h < F(2, 3) or steps < 1:
        raise ValueError("The recursion uses 1/2 < h < 2/3 and at least one step.")
    field, _, _, root = geometry(f_seed, k, trace_only=True)
    x, y, z = range(3)

    def number(value):
        return field.convert(QQ(value.numerator, value.denominator), QQ)

    def stack(normal, *plies):
        if sum(weight for weight, _ in plies) != 1 or min(weight for weight, _ in plies) < 0:
            raise ArithmeticError("Invalid layer shares.")
        children = tuple((number(weight), ply) for weight, ply in plies if weight)
        return children[0][1] if len(children) == 1 else Stack(normal, children)

    def simple(normal, fraction):
        return stack(normal, (fraction, "P1"), (1-fraction, "P2"))

    for step in range(steps):
        ell = h-k
        r = t-(1-k)*ell/(2*k-h)
        if not h/2 < r < k:
            raise ValueError(f"Step {step+1} leaves the continuation interval.")
        initial = exchange(root, x, z)  # put the preserved numerator coefficient on x
        a = (r-ell)/(k-ell)
        b = stack(x, (a/2, initial), (a/2, exchange(initial, y, z)),
                  ((1-a)/2, simple(y, 1-k)), ((1-a)/2, simple(z, 1-k)))
        lam = (k-r)/(k-ell)
        fine = simple(x, 1-r)
        upper = stack(y, (lam, fine), (1-lam, b))
        beta = (k-r)/(k-h+r)
        root = stack(z, (beta/2, fine), (beta/2, exchange(fine, x, y)),
                     ((1-beta)/2, upper), ((1-beta)/2, exchange(upper, x, y)))
        k = r

    mix = stack(z, (F(1, 3), exchange(root, x, z)), (F(2, 3), exchange(root, y, z)))
    scalar = stack(x, (F(1, 2), mix), (F(1, 2), exchange(mix, y, z)))
    f = 1+h-3*k
    check_tensor(field, number(f), number(k), scalar)
    return field, f, k, scalar


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", nargs=2, type=F, metavar=("F", "K"))
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--tree", action="store_true")
    args = parser.parse_args()
    if args.seed is None and args.tree:
        parser.error("--tree requires a seed.")
    samples = [(*args.seed, args.steps)] if args.seed else [
        (F(51, 488), F(115, 244), 1),
        (F(1, 25), F(49, 100), 3),
    ]
    for seed_f, seed_k, steps in samples:
        try:
            field, f, r, result = recursive_tree(seed_f, seed_k, steps)
        except ValueError as error:
            parser.error(str(error))
        if args.tree:
            print(json.dumps(tree_json(result, field)))
        else:
            print(f"{steps} recursive steps from ({seed_f}, {seed_k}) give f={f}, u={r}; "
                  "all three contrast functions verified.")
