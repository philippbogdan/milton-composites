"""Exact spatial laminates with different local concentrations at extremal bulk."""

import sympy as sp

from attainable import AXES, GRAM, IDENTITY, coordinates, cubic_voigt, layer
from verify_bounds import LOADS, Q, matrix_laminate, phase_energy


def core_grain(matrix, core, fraction, normals):
    """Sequential laminate with equal normal weights and the given total core share."""
    green = sp.zeros(6)
    for normal in normals:
        jumps = sp.Matrix.hstack(*(coordinates((e*normal.T+normal*e.T)/2) for e in AXES))
        green += jumps*(jumps.T*matrix*jumps).inv()*jumps.T/len(normals)
    return matrix+fraction*((core-matrix).inv()+(1-fraction)*green).inv()


def branches(matrix, core):
    """Half of each original phase, with local core shares 2/3 and 1/3."""
    matrix = phase_energy(*matrix, True)[:6, :6]
    core = phase_energy(*core, True)[:6, :6]
    x, y, z = AXES
    upper = core_grain(matrix, core, Q(2, 3), [x, y])
    # Polar cosine 1/sqrt(2). Unit length of the normals cancels in the Green map.
    normals = [x+z, (-x+sp.sqrt(3)*y)/2+z, (-x-sp.sqrt(3)*y)/2+z]
    lower = core_grain(matrix, core, Q(1, 3), normals)
    return layer(upper, lower, Q(1, 2), z)


def cubic_rotation_bounds(stiffness):
    """Reuss and Voigt estimates after averaging over the signed permutations."""
    a_inv = b_inv = a = b = 0
    inverse = stiffness.inv()
    for i, loading in enumerate(LOADS):
        strain = coordinates(loading)
        stress = GRAM*strain
        norm = loading.norm()**2
        compliance = (stress.T*inverse*stress)[0]/norm
        energy = (strain.T*stiffness*strain)[0]/norm
        if i < 2:
            a_inv += compliance
            a += energy/4
        else:
            b_inv += 2*compliance/3
            b += energy/6
    return cubic_voigt(1/a_inv, 1/b_inv), cubic_voigt(a, b)


def angular_energy():
    h = sp.symbols("h", positive=True)
    t = (Q(1, 3)+h)/(1+h)
    axial = (1+h)*sp.legendre(4, sp.sqrt(t))-h
    azimuthal = Q(35, 8)*(1+h)**2*t*(1-t)**3
    square = sp.factor(axial**2+azimuthal)
    assert sp.factor(square-Q(7, 12)) == 35*h*(5*h+2)/(36*(1+h)**2)
    # Direct addition theorem over the three fine normals and the signed coarse normal.
    pair_cosine = (3*t-1)/2
    via_pairs = ((1+h)**2*(1+2*sp.legendre(4, pair_cosine))/3
                 -2*h*(1+h)*sp.legendre(4, sp.sqrt(t))+h**2)
    assert sp.factor(square-via_pairs) == 0
    score = Q(1, 2)*(Q(2, 3)*Q(7, 12)+Q(1, 3)*square.subs(h, Q(1, 3)))
    assert score == Q(1393, 3456)


def finite_results():
    soft, stiff = (Q(1), Q(1)), (Q(2), Q(2))
    grain = branches(soft, stiff)
    assert grain*IDENTITY == 3*Q(24, 17)*IDENTITY
    lower, upper = cubic_rotation_bounds(grain)
    assert lower == Q(729962014968027, 521291601527540) and upper == Q(3529, 2520)
    assert Q(7, 5)+Q(29, 100000) < lower <= upper
    return lower, upper


def prescribed_shear(delta):
    alpha = -Q(13, 4)
    soft, high = (Q(1), Q(1)), (1+alpha*delta, 1+delta)
    k_low, m_low = matrix_laminate(soft, high, Q(1, 2))
    k_high, m_high = matrix_laminate(high, soft, Q(1, 2))
    min_bulk = branches(soft, high)
    max_bulk = branches(high, soft)
    assert min_bulk*IDENTITY == 3*k_low*IDENTITY
    assert max_bulk*IDENTITY == 3*k_high*IDENTITY
    B = Q(512, 1715)
    scale = 20/(B*delta**3)
    y0 = (cubic_rotation_bounds(min_bulk)[0]-m_low)*scale
    y1 = (cubic_rotation_bounds(max_bulk)[1]-m_low)*scale
    ytop = (m_high-m_low)*scale
    return k_low, k_high, y0, y1, ytop


def check_edge_width_ratio():
    k, l, m = sp.symbols("k l m", positive=True)
    def fourth(bulk):
        return 32*(1/m-1/(bulk+4*m/3))**2/35
    ratio = sp.factor(fourth(k)/fourth(l))
    assert ratio == ((3*k+m)*(3*l+4*m)/((3*k+4*m)*(3*l+m)))**2
    assert ratio.subs({k: 1, l: 4, m: 1}) == Q(4096, 8281)
    assert Q(1393, 3456)/Q(7, 24) == Q(199, 144)
    # A finite-contrast check of (3) in each shear ordering, with unrelated
    # bulk moduli, using the five-load stiffness trace for the upper estimate.
    soft, high = (Q(1), Q(1)), (Q(4), Q(21, 20))
    z4 = Q(1393, 3456)
    for matrix, core in ((soft, high), (high, soft)):
        k0, m0 = matrix
        n = core[1]
        delta = n-m0
        a, b = 1/(k0+4*m0/3), 1/m0
        B, mean = 32*(a-b)**2/35, (4*a/3+2*b)/5
        base = matrix_laminate(matrix, core, Q(1, 2))[1]
        low, up = cubic_rotation_bounds(branches(matrix, core))
        # For this example even the whole Reuss--Voigt enclosure fits
        # between the two spectral bounds.
        factor = 20*(1+mean*delta/2)**2/(B*delta**3)
        lo, hi = sorted(((low-base)*factor, (up-base)*factor))
        assert z4/max(1, n/m0) < lo <= hi < z4/min(1, n/m0)


def verify_spatial_concentration_layers():
    angular_energy()
    check_edge_width_ratio()
    low, high = finite_results()
    print(f"At spatial bulk 24/17 the two-concentration grain gives shear at least {low}.")
    k_low, k_high, y0, y1, ytop = prescribed_shear(Q(1, 100))
    assert y1 < Q(1, 3) < Q(3, 8) < min(y0, ytop)
    print(f"At 1% shear contrast the entire bulk interval [{k_low},{k_high}] "
          "is attained throughout the prescribed shear interval.")
    k_low, k_high, y0, y1, ytop = prescribed_shear(Q(1, 12))
    assert (k_low, k_high) == (Q(542, 633), Q(1709, 1995))
    assert y1 < 0 < ytop < y0


if __name__ == "__main__":
    verify_spatial_concentration_layers()
