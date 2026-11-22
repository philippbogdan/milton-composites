"""Exact calculations for planar porous and finite-phase constructions."""

import sympy as sp

from verify_bounds import Q


def verify_planar_finite():
    k, m, p, delta, t = sp.symbols("K m p delta t", positive=True)
    a = (k + m)*t + p*delta
    b = m*t + p*delta
    assert sp.expand(m*a - (k+m)*b) == -k*p*delta

    for matrix, core, wanted_k, wanted_mid, wanted_edge in (
        (Q(1), Q(2), Q(7, 5), Q(15, 11), 14/(sp.sqrt(410)-10)),
        (Q(2), Q(1), Q(10, 7), Q(18, 13), 10/(sp.sqrt(203)-7)),
    ):
        difference = core - matrix
        bulk = matrix + difference/2/(1 + difference/(4*matrix))
        assert bulk == wanted_k

        def grain_shear(weight):
            gamma = (1-weight)/matrix + weight/(2*matrix)
            return matrix + difference/2/(1 + difference*gamma/2)

        assert grain_shear(Q(1, 2)) == wanted_mid
        polycrystal = 1/(sp.sqrt((1/grain_shear(0) + 1/bulk)*(1/grain_shear(1) + 1/bulk)) - 1/bulk)
        assert sp.simplify(polycrystal - wanted_edge) == 0
        assert sp.sign(polycrystal - wanted_mid) == sp.sign(difference)
    print("Both extremal planar bulks have positive-length constructed shear intervals for the finite-phase example.")


def verify_planar_void():
    k, m, f = sp.symbols("k m f", positive=True)
    young = 4*k*m/(k + m)
    ratio = (1 - f)/f
    target = 4*f/((9 - 8*f)/k + (9 - 4*f)/m)
    assert sp.factor(1/(1/m + (1 + 9*ratio)/young) - target) == 0
    assert target.subs({k: 1, m: 1, f: Q(1, 2)}) == Q(1, 6)
    shear_shift = k*m/(k + 2*m)
    hs_shear = f*m*shear_shift/(shear_shift + (1 - f)*m)
    assert sp.factor(1/target - 1/hs_shear - 1/(f*young)) == 0

    tangent_moments = [sp.Matrix([0, 1, 0]),
                       sp.Matrix([1, 1, sp.sqrt(2)])/2,
                       sp.Matrix([1, 1, -sp.sqrt(2)])/2]
    moment = sum((v*v.T/3 for v in tangent_moments), sp.zeros(3))
    vertical, shear = sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, sp.sqrt(2)])
    assert (vertical.T*moment.inv()*vertical)[0] == 3
    assert (shear.T*moment.inv()*shear)[0] == 6
    a = sp.Symbol("a")
    assert sp.factor(1 + (1 + a)**2/(a*(1 - a)) - 9
                     - (3*a - 1)**2/(a*(1 - a))) == 0

    # Assemble the porous precursor independently in normalized strain coordinates.
    identity = sp.Matrix([1, 1, 0])
    solid = 2*m*sp.eye(3) + (k - m)*identity*identity.T
    material, remaining = sp.zeros(3), sp.S.One
    for nx, ny in ((1, 0), (1, -1), (1, 1)):
        new_remaining = remaining - Q(1, 6)  # 1/2 solid, three equal tangent weights
        p = new_remaining/remaining
        jumps = sp.Matrix([[nx, 0], [0, ny], [ny/sp.sqrt(2), nx/sp.sqrt(2)]])
        traction = (material - solid)*jumps
        acoustic = jumps.T*((1 - p)*material + p*solid)*jumps
        material = (p*material + (1 - p)*solid
                    - p*(1 - p)*traction*acoustic.inv()*traction.T).applyfunc(sp.factor)
        remaining = new_remaining
    assert remaining == Q(1, 2)
    expected = solid.inv() + moment.inv()/young
    assert (material.inv() - expected).applyfunc(sp.factor) == sp.zeros(3)
    print("The sliced precursor gives planar zero-bulk shear through 1/6 for half of solid (1,1).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_finite()
    verify_planar_void()
