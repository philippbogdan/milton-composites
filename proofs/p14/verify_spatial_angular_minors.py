"""Spatial mixed Hessian minors and the two forbidden angular corners."""

from itertools import product

import numpy as np
import sympy as sp

from verify_bounds import LOADS, Q


def local_contractions():
    # Rotation invariance permits diagonalization of an arbitrary traceless Q.
    x, y = sp.symbols("x y", real=True)
    q = sp.diag(x, y, -x-y)
    unit = sp.eye(3)
    matrix_value = 0
    for F in LOADS:
        T = (unit*(q*F).trace()+2*(q*F+F*q))/7
        matrix_value += (q*T.cofactor_matrix()).trace()/(F*F).trace()
    assert sp.factor(matrix_value+Q(34, 49)*q.det()) == 0
    assert sp.expand((unit/3+q).det()-Q(1, 27)+(q*q).trace()/6-q.det()) == 0

    # The trace-free part of e3^4 gives one nonzero degree-four tensor.
    z = sp.Matrix([0, 0, 1])
    P = z*z.T
    h = P-unit/3
    norm_u, core_value = 0, 0
    for F in LOADS:
        U = P*(P*F).trace()-2*F/15-(unit*(h*F).trace()+2*(h*F+F*h))/7
        U2 = (U*U).trace()/(F*F).trace()
        norm_u += U2
        core_value += (unit/3*(2*F/15+U).cofactor_matrix()).trace()/(F*F).trace()
    assert norm_u == Q(8, 35) and core_value == -Q(2, 135)-norm_u/6
    f = sp.symbols("f", positive=True)
    residual = (-2*f/135-4*f*(1-f)/105
                -Q(34, 49)*(f**3-f)/27+2*f**3/135)
    assert sp.factor(residual+4*f*(1-f)*(5-2*f)/735) == 0


def periodic_minors():
    # A smooth, multiaxial test function with several interacting Fourier
    # triads. Padding avoids aliasing even in products of three fields.
    rng = np.random.default_rng(29)
    data = rng.random((5, 5, 5)) > .63
    f = data.mean()
    amplitudes = np.fft.fftn(data)/data.size
    count = 13
    shape = (count,)*3
    coeff = np.zeros(shape+(3,)*4, dtype=complex)
    I = np.eye(3)
    iso = (np.einsum("ij,kl->ijkl", I, I)+np.einsum("ik,jl->ijkl", I, I)
           +np.einsum("il,jk->ijkl", I, I))/15
    coeff[0, 0, 0] = f*iso
    for wave in product(range(-2, 3), repeat=3):
        if wave == (0, 0, 0):
            continue
        n = np.array(wave)/np.linalg.norm(wave)
        coeff[wave] = amplitudes[wave]*np.einsum("i,j,k,l->ijkl", n, n, n, n)
    field = (np.fft.ifftn(coeff, axes=(0, 1, 2))*count**3).real
    H = np.einsum("...ijkk->...ij", field)
    assert abs(np.linalg.det(H).mean()-f**3/27) < 2e-14
    value = 0.
    for load in LOADS:
        F = np.array(load, dtype=float)
        T = np.einsum("...ijkl,kl->...ij", field, F)/np.linalg.norm(F)
        # For symmetric T, row-wise cross products give its cofactor.
        cofactor = np.stack([np.cross(T[..., (i+1)%3, :], T[..., (i+2)%3, :])
                             for i in range(3)], axis=-2)
        value += np.einsum("...ij,...ij->...", H, cofactor).mean()
    assert abs(value+2*f**3/135) < 2e-14


def endpoint_comparison():
    k, m, n = sp.symbols("k m n", positive=True)
    p, q = 1/k, 1/m
    upper = (6*k+7*m)/10-14*(3*k+m)**2/(10*(21*k+2*m+40*n))
    lower = 15/(2*(21*q+2*p))+56*(3*q+p)**2/(
        (21*q+2*p)*((21*q+2*p)/n+40*q*p))
    gamma = (4/(3*k+4*m)+2/m)/5
    B = 32*(1/(k+4*m/3)-1/m)**2/35
    for shift in (upper, lower):
        assert sp.factor(5*gamma**2*sp.diff(shift, n).subs(n, m)/B) == 1
    assert sp.factor(upper-lower) == 0
    f = sp.symbols("f", positive=True)
    p = 1-f
    shear_shift = m*(9*k+8*m)/(6*(k+2*m))
    W = (6*k+7*m)/10
    h = p*gamma
    d0 = 40/((21*k+42*m)*(m+shear_shift))
    S, P = h+d0*(m+W), p*d0
    assert sp.factor(h*h-S*h+P+p*B/5) == 0
    den = 1+S*(n-m)+P*(n-m)**2
    assert sp.factor((m+upper)*den-(1+(S-h)*(n-m))*(m+upper+p*(n-m))) == 0
    assert sp.factor(den.subs(n, 0)-(21*k+2*m)*(f*m+upper.subs(n, 0))/
                     ((21*k+42*m)*(m+shear_shift))) == 0
    a, b = Q(1, 4), Q(1)
    assert 2*(4*a+3*b)**2/63 + 4*Q(8, 105)*a*a/3 == 32*(a-b)**2/35
    # Conservative constants used in the L4 estimate.
    assert 120+30*756**2+729+2 < 20_000_000
    assert (Q(12, 735)/20_000_000)**2/2 > Q(1, 10**20)


def rational_majorants():
    R, S, P, v, delta = sp.symbols("R S P v delta", nonzero=True)
    polynomial = lambda x: x**2-S*x+P
    A = polynomial(v)**2/(v*(R-v))
    c0, cR = P**2/R, polynomial(R)**2/R
    affine = sp.cancel(A+v*v-c0/v-cR/(R-v))
    assert sp.degree(affine, v) <= 1
    q = 1+S*delta+P*delta**2
    coefficient = delta**2*(1+delta*R)/q**2
    rational = coefficient*A/(1+delta*v)+1/(1+delta*v)
    rest = sp.cancel(rational-coefficient*(c0/v+cR/((1+delta*R)*(R-v))))
    assert sp.degree(rest, v) <= 1
    # For a physical cubic laminate in the two shear orderings, check the
    # bounds on the rational difference with exact arithmetic.
    k, m, f = Q(3), Q(2), Q(2, 7)
    p = 1-f
    g1, g2 = 2/(3*k+4*m), 2/(3*m)
    mean = (2*g1+3*g2)/5
    B = 32*(1/(k+4*m/3)-1/m)**2/35
    W = (6*k+7*m)/10
    d0 = 40*mean/(21*k+42*m)
    S, P = p*mean+d0*(m+W), p*d0
    for n in [Q(1, 3), Q(4), Q(1000)]:
        delta = n-m
        den = 1+S*delta+P*delta**2
        comparison = m+f*delta*(1+(S-p*mean)*delta)/den
        actual = m+f*delta*(Q(2, 5)/(1+p*g1*delta)+Q(3, 5)/(1+p*g2*delta))
        z4 = p*Q(7, 12)
        bound = f*p*B*abs(delta)**3*(1-z4)/(5*den**2)
        assert bound*min(1, n/m) <= abs(comparison-actual) <= bound*max(1, n/m)


def verify_spatial_angular_minors():
    local_contractions()
    periodic_minors()
    endpoint_comparison()
    rational_majorants()
    print("Spatial mixed Hessian minors, angular corner exclusion and both "
          "three-point endpoint coefficients verified.")


if __name__ == "__main__":
    verify_spatial_angular_minors()
