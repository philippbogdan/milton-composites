"""Verify the attainable zero-bulk, positive-shear interval in the 3D void limit."""

import sympy as sp

from attainable import AXES, GRAM, IDENTITY, layer
from verify_bounds import Q, shifted_mean


def laminate_shear(k, m, easy_modes):
    stiffness = 2*m*GRAM + (k - 2*m/3)*IDENTITY*IDENTITY.T
    grains = []
    for mode in easy_modes:
        column = stiffness*mode
        released = stiffness - column*column.T/mode.dot(column)
        grains.append(released.applyfunc(sp.factor))
    x, y, z = AXES
    cx, cy, cz = grains
    a = layer(cx, cy, Q(1, 3), x + y).applyfunc(sp.factor)
    b = layer(cx, cz, Q(1, 3), x + z).applyfunc(sp.factor)
    grain = layer(a, b, Q(1, 2), y + z).applyfunc(sp.factor)
    assert (grain*IDENTITY).applyfunc(sp.factor) == sp.zeros(6, 1)
    augmented = (grain + IDENTITY*IDENTITY.T).inv()
    return sp.factor(5/(2*(sp.trace(GRAM*augmented) - Q(1, 3))))


def verify_porous_3d():
    k, m = sp.symbols("K M", positive=True)
    axes = [sp.eye(6)[:, j] for j in range(3)]
    shear = laminate_shear(k, m, axes)
    formula = 45*k*m*(3*k + m)*(3*k + 2*m)/(513*k**3 + 621*k**2*m + 192*k*m**2 + 8*m**3)
    assert sp.cancel(shear - formula) == 0
    example = formula.subs({k: Q(4, 11), m: Q(17, 52)})
    assert example == Q(309587085, 1386174499)
    bulk, u = sp.symbols("bulk u", positive=True)
    shift = 4*u/3
    fraction = shift*(k-bulk)/(k*(bulk+shift))
    assert sp.cancel(shifted_mean(0, k, fraction, shift) - bulk) == 0
    q = 4*(3*m+2*u)/(5*(3*k+4*u))
    curve = (m*bulk+u*q*(k-bulk))/(bulk+q*(k-bulk))
    assert sp.cancel(shifted_mean(u, m, fraction, 2*u/3) - curve) == 0
    mid = curve.subs({k: Q(4, 11), m: Q(17, 52), bulk: Q(2, 11), u: example})
    assert mid == Q(413873024535873307165, 1431662596755611294667)
    plane_shear = laminate_shear(k, m, [IDENTITY-axis for axis in axes])
    plane_formula = 90*k*m*(15*k+2*m)*(21*k+m)/(29457*k**3+6768*k**2*m+399*k*m**2+4*m**3)
    assert sp.cancel(plane_shear-plane_formula) == 0
    numerator, denominator = sp.fraction(sp.factor(plane_formula-formula))
    assert all(value>0 for value in sp.Poly(numerator, k, m).coeffs())
    assert all(value>0 for value in sp.Poly(denominator, k, m).coeffs())
    plane_example = plane_formula.subs({k: Q(4, 11), m: Q(17, 52)})
    assert plane_example == Q(24350210100, 80691216367)
    midpoint = curve.subs({k: Q(4, 11), m: Q(17, 52), bulk: Q(2, 11), u: plane_example})
    assert midpoint == Q(1759350407451559899242965, 5532866588701038833249583)
    print(f"At zero 3D bulk, half of solid (1,1) realizes every limiting shear through {plane_example}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_porous_3d()
