"""Evaluate the three additional laminate node tables for every contrast."""

import json
from dataclasses import dataclass
from functools import cache
from fractions import Fraction
from pathlib import Path

from sympy import QQ

from verify_band import evaluate_tree


@dataclass(eq=False, frozen=True)
class Layer:
    # The graph shares submaterials, so caching uses node identity.
    normal: int
    plies: tuple


def rational(text):
    q = Fraction(text)
    return QQ(q.numerator, q.denominator)


def main():
    path = Path(__file__).with_name("examples") / "reflected_points.json"
    data = json.loads(path.read_text())
    f = rational(data["phase1_fraction"])
    table = {}
    for name, normal, plies in data["nodes"]:
        assert name not in table and normal in "xyz"
        assert all(base in table or base in ("P1", "P2") for _, base, *_ in plies)
        shares = [rational(p[0]) for p in plies]
        assert all(s > 0 for s in shares) and sum(shares) == 1
        table[name] = normal, plies

    @cache
    def node(name, axes="xyz", swapped=False):
        assert sorted(axes) == list("xyz")
        if name in ("P1", "P2"):
            return ("P2" if name == "P1" else "P1") if swapped else name
        normal, plies = table[name]
        children = []
        for share, base, *turn in plies:
            local_axes = turn[0] if turn else "xyz"
            child_axes = "".join(axes["xyz".index(a)] for a in local_axes)
            children.append((rational(share), node(base, child_axes, swapped)))
        return Layer("xyz".index(axes["xyz".index(normal)]), tuple(children))

    @cache
    def depth(ply):
        return 0 if isinstance(ply, str) else 1 + max(depth(c) for _, c in ply.plies)

    for example in data["examples"]:
        r = rational(example["u"])
        trace = node(*example["trace"])
        field, supplied_f, entries = evaluate_tree(QQ, trace)
        s = field.gens[0] - field.one
        q = tuple(map(rational, example["q_at_trace"]))
        assert supplied_f == f and sum(q) == f*(f+3*r-1)
        assert all(not (entry - (1+(f+r)*s + qj*s**2)/(1+r*s)) for entry, qj in zip(entries, q))
        isotropic = node(*example["isotropic"])
        _, supplied_f, entries = evaluate_tree(QQ, isotropic)
        target = 1+f*s-f*(1-f)*s**2/(3*(1+r*s))
        assert supplied_f == f and all(not (entry-target) for entry in entries)
        assert depth(isotropic) == example["depth"]
        exchanged = node(*example["isotropic"], swapped=True)
        _, swapped_f, swapped_entries = evaluate_tree(QQ, exchanged)
        swapped_target = 1+(1-f)*s-f*(1-f)*s**2/(3*(1+(1-r)*s))
        assert swapped_f == 1-f and all(not (entry-swapped_target) for entry in swapped_entries)
        print(f"Verified both phase orders at u={r} and u={1-r}, depth {depth(isotropic)}.")


if __name__ == "__main__":
    main()
