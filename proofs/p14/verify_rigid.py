"""Exact checks for the two infinite-bulk constructions."""

import sympy as sp

from attainable import GRAM, IDENTITY
from verify_bounds import Q


def stress_layer(first, second, p, jumps):
    difference = (first - second)*jumps
    acoustic = jumps.T*((1 - p)*first + p*second)*jumps
    result = p*first + (1 - p)*second - p*(1 - p)*difference*acoustic.inv()*difference.T
    return result.applyfunc(sp.factor)


def verify_rigid():
    k, m = sp.symbols("K M", positive=True)
    compliance = GRAM/(2*m) + (1/(9*k) - 1/(6*m))*IDENTITY*IDENTITY.T
    oriented = []
    for j in range(3):
        stress = IDENTITY - sp.eye(6)[:, j]
        column = compliance*stress
        released = compliance - column*column.T/(stress.T*column)[0]
        oriented.append(released.applyfunc(sp.factor))
    wx, wy, wz = (sp.eye(6)[:, idx] for idx in ((1, 2, 5), (0, 2, 4), (0, 1, 3)))
    a = stress_layer(oriented[0], oriented[1], Q(1, 3), wz)
    b = stress_layer(oriented[0], oriented[2], Q(1, 3), wy)
    grain = stress_layer(a, b, Q(1, 2), wx)
    assert (grain*IDENTITY).applyfunc(sp.factor) == sp.zeros(6, 1)
    augmented = (grain + IDENTITY*IDENTITY.T).inv()
    upper = sp.factor((sp.trace(GRAM*augmented) - Q(1, 3))/10)
    assert sp.cancel(upper - (3*k + 40*m)/36) == 0
    assert upper.subs({k: Q(10, 3), m: Q(53, 18)}) == Q(575, 162)

    d = 1/(k + m)
    plane = stress_layer(sp.diag(0, d, 1/m), sp.diag(d, 0, 1/m),
                         Q(1, 2), sp.Matrix([1, 1, -1]))
    trace, diagonal = sp.Matrix([1, 1, 0]), sp.Matrix([1, -1, 0])
    bulk = sp.factor(1/(trace.T*plane*trace)[0])
    shear_a = sp.factor(1/(diagonal.T*plane*diagonal)[0])
    shear_b = sp.factor(1/plane[2, 2])
    assert bulk == k + m and shear_a == k + 2*m and shear_b == m
    assert sp.factor((1 + bulk/shear_a)*(1 + bulk/shear_b) - (3 + 2*k/m)) == 0
    print("Both rigid-limit constructions have divergent bulk and finite shear thresholds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_rigid()
