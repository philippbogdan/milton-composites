"""Certify the rounded 42-step laminate by rational matrix-order enclosures."""

import csv
from pathlib import Path

import sympy as sp

from verify_rare_sheet_finite_tests import laminate


Q = sp.Rational
I = sp.eye(3)
SCALE = 2**100


def rotation(quaternion):
    w, x, y, z = quaternion
    skew = sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    norm_sq = sum(t*t for t in quaternion)
    assert norm_sq > 0
    result = I + 2 * (w*skew + skew**2) / norm_sq
    assert result.T * result == I and result.det() == 1
    return result


def directed_round(matrix, upper):
    # Entry errors are below 1/SCALE, hence their operator norm is below 3/SCALE.
    rounded = matrix.applyfunc(lambda x: sp.floor(x*SCALE) / SCALE)
    return rounded + (1 if upper else -1) * Q(3, SCALE) * I


def data():
    path = Path(__file__).with_name("oblique_ratio25_recipe.csv")
    steps = []
    with path.open(newline="") as stream:
        rows = csv.reader(stream)
        assert next(rows) == "left right share_units nx ny nz qw qx qy qz".split()
        for row in rows:
            left, right, share, nx, ny, nz, *quat = map(int, row)
            assert 0 <= left < len(steps)+2 and 0 <= right < len(steps)+2
            normal = sp.Matrix([nx, ny, nz])
            assert normal.dot(normal) > 0
            steps.append((left, right, share, normal, rotation(quat)))
    assert len(steps) == 42
    return steps


def trace_bounds(steps, z):
    half = Q(1, 2)
    nodes = [(1, z*I, z*I), (0, I, I)]
    for k, (i, j, units, n, rot) in enumerate(steps):
        fi, alo, ahi = nodes[i]
        fj, blo, bhi = nodes[j]
        if units == -1:
            assert k == len(steps)-1 and fi != fj
            c = (half-fj) / (fi-fj)
        else:
            c = Q(units, 100000)
        assert 0 <= c <= 1
        lo = directed_round(laminate(rot*alo*rot.T, blo, c, n), False)
        hi = directed_round(laminate(rot*ahi*rot.T, bhi, c, n), True)
        assert lo[0, 0] > 0 and lo[:2, :2].det() > 0 and lo.det() > 0
        nodes.append((c*fi + (1-c)*fj, lo, hi))
    fraction, lo, hi = nodes[-1]
    assert fraction == half
    return lo.trace()/3, hi.trace()/3


def main():
    steps = data()
    h_lo, h_hi = trace_bounds(steps, Q(25))
    l_lo, l_hi = trace_bounds(steps, Q(1, 25))
    score_lo = (841*h_lo/25 + 10201*l_lo)/16900
    score_hi = (841*h_hi/25 + 10201*l_hi)/16900
    assert Q("3.640517015") < h_lo <= h_hi < Q("3.640517018")
    assert Q(".4278261720") < l_lo <= l_hi < Q(".4278261722")
    assert Q(".26548649548") < score_lo <= score_hi < Q(".26548649549")
    assert score_hi-score_lo < Q(1, 10**21)
    print("Conductivity at 25 and 1/25", float(h_lo), float(l_lo))
    print("Score enclosed between 0.26548649548 and 0.26548649549")


if __name__ == "__main__":
    main()
