"""Certified lower shear bounds at the spatial maximum bulk, at any core fraction."""

from fractions import Fraction as F
from functools import lru_cache


# Matrix bulk, matrix shear, and the two trial coefficients. Core shear is one.
TRIALS = (
    (1, 10, F(19, 20), -F(13, 5)),
    (10, 10, F(22, 25), -F(51, 10)),
    (1, 2, F(17, 10), -F(23, 20)),
    (2, 2, F(23, 12), -F(4, 3)),
    (10, 10, F(11, 10), -F(33, 10)),
    (2, 2, F(19, 10), -F(11, 10)),
    (1, 10, F(11, 12), -F(9, 4)),
    (1, 10, F(37, 40), -F(7, 3)),
    (1, 10, F(1), -F(3)),
    (1, 10, F(437, 462), -F(985, 379)),
    (10, 10, F(311, 353), -F(2943, 575)),
    (2, 2, F(371, 193), -F(437, 324)),
    (1, 2, F(113, 67), -F(74, 65)),
)


def axial_cost(s, y, f, bulk, shear):
    """Cross term and compliance norm on H=diag(s,s,1-2s), U=y STF(e3^4)."""
    v = 1-2*s
    q = F(1, 3)-s
    a = y/35+2*q/7-f/15              # T_1122
    b = -4*y/35-q/7-f/15             # T_1133
    c = 8*y/35-12*q/7-f/5            # T_3333
    tangent = v*(2*b-4*a)+2*s*(c-b)
    normal = 2*s*(2*b-4*a)
    trace = 2*tangent+normal
    dev = ((normal-tangent)/3)**2+8*(s*b)**2+8*(v*a)**2
    return -q*trace, dev/shear+trace**2/(27*bulk)


@lru_cache(maxsize=256)
def reference_floor(f, trial):
    """Evaluate one of the polynomially certified trials in core shear units."""
    bulk, shear, h, r = trial
    f, bulk, shear = map(F, (f, bulk, shear))
    p = 1-f
    if f == 0 or f == 1:
        return p*shear+f
    d = 1-1/shear
    b = 2/shear+2/(3*bulk)-(3/(5*shear)+8/(15*bulk))*h
    lam = d*h*h-r*r/shear
    cap = 7*(8+f)/72

    def vertex(s, center):
        def value(y):
            cross, cost = axial_cost(s, y, f, bulk, shear)
            defect = (64-80*s)/245*(y-center)**2
            return (2*r*b*cross+r*r*cost-lam*defect
                    -(d*h*h-lam)*F(8, 35)*y*y)

        zero, plus, minus = (value(F(y)) for y in (0, 1, -1))
        return zero+(plus-minus)**2/(8*(2*zero-plus-minus))

    # Integrating the affine function of 1,e2,e3 uses the bulk-edge minor means.
    average = (p**3*vertex(F(1, 3), F(0))
               +4*p*p*f/3*vertex(F(1, 2), -F(1, 12))
               +p*f*(2+f)/3*vertex(F(0), -F(1, 8)))
    quadratic = (p+f/shear+4/(15*bulk)*(1-4*h/5)**2
                 +7/(90*shear)*(-6+48*h/35)**2+8*h*h/175
                 +(average-lam*F(8, 35)*p*f*(1-cap))/(5*p*f))
    return 1/(1/shear+f*d-p*f*d*d/quadratic)


def cofactor_floor(matrix, core, f):
    """Apply the reference trials with the largest admissible modulus scales."""
    k, m = map(F, matrix)
    l, n = map(F, core)
    f = F(f)
    if min(k, l, m, n) <= 0 or not 0 <= f <= 1 or n > m:
        raise ValueError("Require positive moduli, a softer shear core and a fraction in [0,1].")
    if f == 0 or f == 1 or m == n:
        return (1-f)*m+f*n
    if k == l:
        from finite_staircase_sections import shear_shift, shifted
        return shifted(f, n, m, shear_shift(3, k, n))
    return max(min(k/trial[0], m/trial[1], n)*reference_floor(f, trial)
               for trial in TRIALS)
