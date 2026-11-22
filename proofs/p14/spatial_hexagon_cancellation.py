"""Exact spatial angular segments from laminating six normals on one cone."""

from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path


@lru_cache(maxsize=1)
def recipes():
    return json.loads(Path(__file__).with_name("spatial_hexagon_recipes.json").read_text())


def terminal_cores(rows, h):
    """Yield local core mass and terminal azimuthal parameters for each path.

    Entries in the recipe refer to earlier entries, with the root in the last row.
    A split L preserves volume. A coating P retains only its core-bearing child.
    """
    h = F(h)
    step = (1-h)/6

    def walk(index, state, share):
        density = h + step*sum(state)
        if not 0 <= density <= 1:
            raise ValueError("The recipe requires a local density outside [0,1]")
        tag, *args = rows[index]
        if tag == "T":
            u, v = args
            final = (1+u, 1+u+v, 1+v, 1-u, 1-u-v, 1-v)
            if any(a>b for a,b in zip(state, final)):
                raise ValueError("A finishing coating would require a negative increment")
            yield share*density, u, v
            return
        j = args[0]

        def replace(value):
            return state[:j] + (value,) + state[j+1:]

        if tag == "P":
            _, right, child = args
            if not state[j] < right:
                raise ValueError("A matrix coating must increase the surviving density")
            child_density = density + step*(right-state[j])
            yield from walk(child, replace(right), share*density/child_density)
        elif tag == "L":
            _, left, right, lo, hi = args
            if not left < state[j] < right:
                raise ValueError("A split must bracket its parent")
            low_share = F(right-state[j], right-left)
            yield from walk(lo, replace(left), share*low_share)
            yield from walk(hi, replace(right), share*(1-low_share))
        else:
            raise ValueError(f"Unknown recipe entry {tag!r}")

    yield from walk(len(rows)-1, (0,)*6, F(1))


@lru_cache(maxsize=1)
def refined_recipe():
    return json.loads(Path(__file__).with_name("spatial_hexagon_refined.json").read_text())


def canonical_hexagon(state):
    """Choose the lexicographically first cyclic ordering, allowing a reflection."""
    reverse = state[::-1]
    return min(ring[j:]+ring[:j] for ring in (state,reverse) for j in range(6))


@lru_cache(maxsize=256)
def refined_moment(h):
    """Core-mass-weighted high-branch payoff of the quarter-step recipe."""
    recipe = refined_recipe()
    rows, units = recipe["rows"], recipe["units"]
    h = F(h)
    step = (1-h)/(6*units)

    @lru_cache(maxsize=None)
    def visit(index, state):
        density = h+step*sum(state)
        if not 0 <= density <= 1:
            raise ValueError("A local density is outside [0,1]")
        tag, *args = rows[index]
        if tag == "T":
            u,v = args
            final = (units+u,units+u+v,units+v,units-u,units-u-v,units-v)
            if any(a>b for a,b in zip(state,final)):
                raise ValueError("A finishing layer would need a negative increment")
            return density*F(u*u+u*v+v*v,3*units**2)
        j = args[0]

        def child(value, row):
            if not 0 <= row < index:
                raise ValueError("A child must refer to an earlier row")
            changed = state[:j]+(value,)+state[j+1:]
            return visit(row,canonical_hexagon(changed))

        if tag == "P":
            _, high, row = args
            if high <= state[j]:
                raise ValueError("A coating must increase the surviving density")
            share = density/(density+step*(high-state[j]))
            return share*child(high,row)
        if tag == "L":
            _, low, high, left, right = args
            if not low < state[j] < high:
                raise ValueError("The child coordinates must bracket their parent")
            share = F(high-state[j],high-low)
            return share*child(low,left)+(1-share)*child(high,right)
        raise ValueError(f"Unknown layer operation {tag!r}")

    return visit(len(rows)-1,(0,)*6)


@lru_cache(maxsize=256)
def cone_extent(f):
    """Attained right endpoint at fourth statistic zero, or zero outside the recipe range."""
    f = F(f)
    if not 0 < f < 1:
        raise ValueError("Require an interior volume fraction")
    if f < F(3,8):
        return F(0)
    h = (7*f+3)/10
    low = (8*f-3)/5
    trees = [recipes()["short"]]
    # The smallest sum of the six coordinates in either longer tree is -11.
    if f >= F(59,119):
        trees.extend((recipes()["deep"], recipes()["extended"]))
    moment = max(sum(mass*(u*u+u*v+v*v)/3
                     for mass,u,v in terminal_cores(rows, h)) for rows in trees)
    if f >= F(59,119):
        moment = max(moment, refined_moment(h))
    return (1-f)*(49*low + 2*(4*h+9*moment))/(75*f)
