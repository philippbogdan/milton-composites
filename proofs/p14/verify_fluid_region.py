"""Exact checks for fluid substitution, the planar pressure relay and the finite-contrast gap."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import matrix_pair, shear_shift


def same(first, second):
    assert sp.cancel(first - second) == 0


def verify_substitution():
    k, l, b, f, dry, bulk = sp.symbols("k l b f D K", positive=True)
    a = f/k + (1-f)/l
    filled = dry + (1-dry/k)**2/(a-dry/k**2)
    dry_max = shifted_mean(k, 0, f, b)
    same(filled.subs(dry, 0), 1/a)
    same(filled.subs(dry, dry_max), shifted_mean(k, l, f, b))
    same(sp.diff(filled, dry), (a-1/k)**2/(a-dry/k**2)**2)
    inverse = (a*bulk-1)/(a-2/k+bulk/k**2)
    same(inverse.subs(bulk, filled), dry)

    # Test the anisotropic rank-one update and its inverse in an orthonormal
    # planar strain basis. The dry tensor couples dilation and both shear modes.
    identity = sp.Matrix([1, 1, 0])
    dry_tensor = sp.Matrix([[8, 2, 1], [2, 5, -1], [1, -1, 4]])/10
    for k, l in [(Q(2), Q(1)), (Q(1), Q(3))]:
        a = Q(2, 5)/k + Q(3, 5)/l
        direction = identity/(2*k)
        w = identity - dry_tensor*direction
        g = a - direction.dot(dry_tensor*direction)
        wet_tensor = dry_tensor + w*w.T/g
        numerator = identity - wet_tensor*direction
        denominator = a - 2/k + direction.dot(wet_tensor*direction)
        assert wet_tensor - numerator*numerator.T/denominator == dry_tensor
        strain = sp.Matrix(sp.symbols("e1:4"))
        pressure = sp.Symbol("p")
        residual = strain - pressure*direction
        objective = (2*pressure*identity.dot(strain) - a*pressure**2
                     + residual.dot(dry_tensor*residual))
        optimum = w.dot(strain)/g
        same(sp.diff(objective, pressure).subs(pressure, optimum), 0)
        same(objective.subs(pressure, optimum), strain.dot(wet_tensor*strain))


def verify_relay():
    p, q = sp.symbols("p q")
    width, cosine = Q(1, 2), 3/sp.sqrt(10)
    columns = []
    for x, sine in [(2, 1/sp.sqrt(10)), (4, -1/sp.sqrt(10)), (6, 1/sp.sqrt(10))]:
        tangent = sp.Matrix([cosine, sine])
        normal = sp.Matrix([-sine, cosine])
        stress = p*tangent*tangent.T + q*normal*normal.T
        assert (stress*tangent - p*tangent).applyfunc(sp.expand) == sp.zeros(2, 1)
        assert (stress*normal - q*normal).applyfunc(sp.expand) == sp.zeros(2, 1)
        assert sp.Matrix.hstack(tangent, normal).det() == 1
        center = sp.Matrix([x, 0]) + width*normal/2
        force = width*normal
        moment = sp.det(sp.Matrix.hstack(center, force))
        same(moment, width*x*cosine)
        columns.append(force.col_join(sp.Matrix([moment])))
    transmission = sp.Matrix.hstack(*columns)
    loads = sp.Matrix(sp.symbols("Fx Fy moment"))
    assert transmission.det() != 0
    assert transmission*transmission.inv()*loads == loads


def verify_fluid_region():
    verify_substitution()
    verify_relay()
    finite_bulk, fluid_bulk, shear, fraction = sp.symbols("k l m f", positive=True)
    for dimension, cap in [
        (2, fraction*shear/(2-fraction)), (3, 3*fraction*shear/(5-2*fraction)),
    ]:
        b = 2*Q(dimension-1, dimension)*shear
        limits = shifted_mean(finite_bulk, fluid_bulk, fraction, b)
        same(sp.limit(limits, finite_bulk, sp.oo), (fluid_bulk+fraction*b)/(1-fraction))
        same(sp.limit(limits, fluid_bulk, sp.oo), (finite_bulk+(1-fraction)*b)/fraction)
        dry_cap = shifted_mean(shear, 0, fraction, shear_shift(dimension, finite_bulk, shear))
        same(sp.limit(dry_cap, finite_bulk, sp.oo), cap)
    f = Q(1, 2)
    k, l, m = Q(1), Q(1, 2), Q(1)
    variable = sp.Symbol("x", positive=True)
    for dimension, upper_bulk, upper_shear, gap, edge in [
        (2, Q(5, 7), Q(1, 5), Q(4, 675), Q(1, 7)),
        (3, Q(18, 25), Q(17, 52), Q(35, 16731), Q(5, 16)),
    ]:
        beta = Q(2*(dimension-1), dimension)
        b = beta*m
        s = shear_shift(dimension, k, m)
        assert shifted_mean(k, l, f, 0) == Q(2, 3)
        assert matrix_pair(dimension, (k, m), (l, 0), 1-f) == (upper_bulk, upper_shear)
        slope_bulk = sp.diff(shifted_mean(k, l, f, beta*variable), variable).subs(variable, 0)
        inner = shifted_mean(k, l, variable, b)
        ceiling = shifted_mean(m, 0, f, shear_shift(dimension, inner, m))
        slope_shear = sp.diff(ceiling, variable).subs(variable, 1)
        derivative = sp.diff(shear_shift(dimension, variable, m), variable).subs(variable, k)
        same(slope_shear, f*(1-f)*m**2/((1-f)*m+s)**2 * derivative*(k-l)*(k+b)/(l+b))
        assert slope_bulk*slope_shear == gap
        assert ceiling.subs(variable, 0) == edge
    assert matrix_pair(3, (m, m), (Q(2), 0), f) == (Q(24, 17), Q(17, 52))
    assert shifted_mean(m, Q(2), f, 0) == Q(4, 3)
    solid, fluid = (Q(1, 10), Q(1)), (Q(10), Q(0))
    grain = matrix_pair(2, solid, fluid, Q(1, 4))
    composite = matrix_pair(2, grain, fluid, Q(1, 3))
    assert (1-Q(1, 3))*(1-Q(1, 4)) == f
    assert grain == (Q(13, 31), Q(3, 25))
    assert composite == (Q(163, 244), Q(39, 743))
    assert composite[1] > matrix_pair(2, solid, fluid, 1-f)[1] == Q(1, 23)
    print("Solid–fluid rectangles at half fractions have upper corners (5/7,1/5) and (18/25,17/52).")
    print("Pressure relay, tensor inversion and squared gap constants 4/675 and 35/16731 pass.")


if __name__ == "__main__":
    verify_fluid_region()
