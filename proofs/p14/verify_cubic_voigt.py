"""Traction-preserving rotations, cubic averages, and exact conditional shear limits."""

import sympy as sp

from attainable import AXES, cubic_coating, cubic_voigt, layer, rotate, rotation
from verify_bounds import Q, phase_energy, shifted_mean
from verify_near_shear import shear_shift


def cubic_energy(bulk, diagonal, off_diagonal):
    return (phase_energy(bulk, diagonal, True)[:6, :6]
            + sp.diag(0, 0, 0, *[4*(off_diagonal-diagonal)]*3))


def check_rotation_step():
    # These moduli test both signs of the anisotropy. The inverses here are
    # full six-component compliances, including the hydrostatic eigenvalue.
    u = Q(2, 11)
    for a, b in ((Q(7), Q(2)), (Q(2), Q(7))):
        k, d = Q(5, 2), a-b
        grain = cubic_energy(k, a, b)
        variants = []
        for i, normal in enumerate(AXES):
            other = rotate(grain, rotation(i, sp.sqrt(2)/2, sp.sqrt(2)/2))
            variant = layer(grain, other, 1-u, normal)
            assert variant == (1-u)*grain + u*other
            variants.append(variant)
        upper = sum(variants, sp.zeros(6))/3
        lower = (sum((c.inv() for c in variants), sp.zeros(6))/3).inv()
        assert upper == cubic_energy(k, a-u*d/2, b+u*d/3)
        assert lower == cubic_energy(k, 2*a*(a-u*d)/(2*a-u*d),
                                     3*b*(b+u*d)/(3*b+2*u*d))
        assert cubic_voigt(a-u*d/2, b+u*d/3) == cubic_voigt(a, b)


def check_conditional_limits():
    k, m, n, f = sp.symbols("k m n f", positive=True)
    p = 1-f
    s, W = shear_shift(3, k, m), (6*k+7*m)/10
    d1, d2 = 2/(3*k+4*m), 2/(3*m)
    assert sp.cancel(Q(2, 5)/d1 + Q(3, 5)/d2 - m-W) == 0
    assert sp.cancel(W-s-(3*k+m)**2/(15*(k+2*m))) == 0
    floor = shifted_mean(m, n, f, s)
    assert sp.cancel((m+p*s)/f-floor-p*(m+s)**2/(f*(f*n+p*m+s))) == 0
    _, a, b = cubic_coating((k, m), (1, n, n), p, 1)
    upper = cubic_voigt(a, b)
    assert sp.cancel(sp.limit(upper, n, sp.oo) - (m+p*W)/f) == 0
    for kmat, targets in [(0, (Q(8, 3), Q(27, 10))), (1, (Q(53, 18), Q(33, 10)))]:
        params = {k: kmat, m: 1, f: Q(1, 2)}
        assert tuple(v.subs(params) for v in ((m+p*s)/f, (m+p*W)/f)) == targets
    for kmat, l, targets in [(0, 1, (Q(4, 11), Q(18, 13), Q(277, 200))),
                              (1, 2, (Q(24, 17), Q(123, 88), Q(7, 5)))]:
        params = {k: kmat, m: 1, n: 2, f: Q(1, 2)}
        assert (shifted_mean(kmat, l, Q(1, 2), Q(4, 3)),
                floor.subs(params), upper.subs(params)) == targets
    l, eps = sp.symbols("l eps", positive=True)
    _, a, b = cubic_coating((l, eps), (k, m, m), f, 1)
    limit = sp.factor(sp.limit(cubic_voigt(a, b), eps, 0))
    assert sp.cancel(limit - 2*f*m/(5*(1+2*p*m/(3*l)))) == 0
    assert limit.subs({l: Q(1, 2), m: 1, f: Q(1, 2)}) == Q(3, 25)
    assert limit.subs({l: 1, m: 1, f: Q(1, 2)}) == Q(3, 20)


def verify_cubic_voigt():
    check_rotation_step()
    check_conditional_limits()
    print("Cubic rotation laminate, its arithmetic and harmonic bounds, and "
          "both limiting spatial shear endpoints verified.")


if __name__ == "__main__":
    verify_cubic_voigt()
