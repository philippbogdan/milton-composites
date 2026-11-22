"""Spatial angular projections and finite-contrast cone laminates at fixed fractions."""

import numpy as np
import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def projection_and_cone():
    a, b = sp.symbols("a b", positive=True)
    P = sp.diag(4*a/3, b, b, 0, 0)
    H = sp.diag(Q(1, 3), Q(1, 6), Q(1, 6), -Q(1, 3), -Q(1, 3))
    scalar = P.trace()*sp.eye(5)/5
    degree2 = (P*H).trace()/(H*H).trace()*H
    degree4 = P - scalar - degree2
    assert degree4.trace() == 0 and sp.expand((degree4*H).trace()) == 0
    assert sp.factor((degree2*degree2).trace()) == 2*(4*a+3*b)**2/63
    assert sp.factor((degree4*degree4).trace()) == 32*(a-b)**2/35
    squared_cosine = (15+2*sp.sqrt(30))/35
    c = (5+3*sp.sqrt(30))/35
    assert sp.simplify((3*squared_cosine-1)/2 - c) == 0
    assert sp.expand(35*squared_cosine**2-30*squared_cosine+3) == 0
    # On the three axes the norm of the mean harmonic is the mean of
    # P_4(N.N') over all nine pairs, in units of its single-normal norm.
    assert (1+2*sp.legendre(4, 0))/3 == Q(7, 12)


def finite_constants():
    a, b = Q(3, 7), Q(1)
    B, mean = 32*(a-b)**2/35, (4*a/3+2*b)/5
    coeff = lambda alpha: 2*(4*a+3*b)**2/63+4*alpha*a**2/3
    A = coeff(-Q(9, 2))
    assert B/abs(A) == Q(64, 85)
    assert (A+B)/(2*A) == Q(21, 170) and (A-B)/(2*A) == Q(149, 170)
    c = (5+3*sp.sqrt(30))/35
    assert Q(21, 170) < c**2/2
    d = sp.symbols("d")
    bulk = lambda shift: shifted_mean(1-9*d/2, 1, Q(1, 2), shift)
    span = sp.factor(bulk(4*(1+d)/3)-bulk(Q(4, 3)))
    assert sp.limit(span/d**3, d, 0) == Q(243, 196)
    A, delta = coeff(1), Q(1, 100)
    error = 5*mean*delta/(1-delta)+A*delta/4
    assert B/A == Q(256, 815) and B/coeff(0) == Q(256, 605)
    assert (B+2*error)/A == Q(134033, 358600) < Q(3, 8)
    assert B/A + delta/(1+delta) + delta/2 < Q(1, 3)
    alpha, delta = -Q(9, 2), Q(1, 100000)
    residual = 5*mean*alpha**2*delta/(1-abs(alpha)*delta)
    assert 3*residual/(2*abs(coeff(alpha)))+delta/4 < Q(1, 500)


def basis_and_green(normals, weights, k, m):
    basis = [np.eye(3)/np.sqrt(3), np.diag([-1, -1, 2])/np.sqrt(6),
             np.diag([1, -1, 0])/np.sqrt(2)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        F = np.zeros((3, 3))
        F[i, j] = F[j, i] = 1/np.sqrt(2)
        basis.append(F)
    basis = np.array(basis)
    G = np.zeros((6, 6))
    for v, w in zip(normals, weights, strict=True):
        Fv = basis @ v
        vFv = Fv @ v
        G += w*(Fv @ Fv.T/m + (1/(k+4*m/3)-1/m)*np.outer(vFv, vFv))
    return G


def normal_rule():
    h = np.sqrt((15+2*np.sqrt(30))/35)
    angles = np.arange(8)*np.pi/4
    ring = np.column_stack((np.sqrt(1-h*h)*np.cos(angles), np.sqrt(1-h*h)*np.sin(angles),
                            np.full(8, h)))
    axes = np.eye(3)
    face = [(axes[i]+sign*axes[j])/np.sqrt(2)
            for i, j in ((0, 1), (0, 2), (1, 2)) for sign in (1, -1)]
    iso = np.vstack((axes, face))
    weights = np.array([1/15]*3 + [2/15]*6)
    e = np.eye(3)
    fourth = sum(w*np.einsum("i,j,k,l->ijkl", v, v, v, v) for v, w in zip(iso, weights))
    target = (np.einsum("ij,kl->ijkl", e, e)+np.einsum("ik,jl->ijkl", e, e)
              +np.einsum("il,jk->ijkl", e, e))/15
    np.testing.assert_allclose(fourth, target, atol=1e-15)
    return ring, iso, weights


def normalized_laminate(delta, complementary):
    alpha, f = -4.5, .5
    matrix, core = ((1., 1.), (1+alpha*delta, 1+delta))
    if complementary:
        matrix, core = core, matrix
    k, m = matrix
    c = (5+3*np.sqrt(30))/35
    r = np.sqrt((21/170)/(f*c*c))
    ring, iso, weights = normal_rule()
    G = (r*basis_and_green(ring, np.full(8, 1/8), k, m)
         +(1-r)*basis_and_green(iso, weights, k, m))
    ref = np.diag([3*k]+[2*m]*5)
    diff = np.diag([3*(core[0]-k)]+[2*(core[1]-m)]*5)
    C = ref + f*np.linalg.inv(np.linalg.inv(diff)+(1-f)*G)
    S = np.linalg.inv(C)
    bulk_bounds = np.array([1/(3*S[0, 0]), C[0, 0]/3])
    shear_bounds = np.array([5/(2*np.trace(S[1:, 1:])), np.trace(C[1:, 1:])/10])
    # The second factor in each denominator is evaluated without subtracting
    # neighboring shifted means, whose difference has order delta cubed.
    base = 1+(1-f)*alpha*delta+4/3
    span = f*(1-f)*alpha**2*(4/3)*delta**3/(base*(base+4*delta/3))
    k0 = shifted_mean(1+alpha*delta, 1., f, 4/3)
    m0 = shifted_mean(1+delta, 1., f, shear_shift(3, 1., 1.))
    return (bulk_bounds-k0)/span, 5*(shear_bounds-m0)/(f*(1-f)*delta**3)


def verify_spatial_cubic_sections():
    projection_and_cone()
    finite_constants()
    A, B = -136/343, 512/1715
    for complement in (False, True):
        target = (149 if complement else 21)/170
        target_y = A*target+B*int(complement)
        errors = []
        for delta in (.02, .01, .005, .002, .001):
            t, y = normalized_laminate(delta, complement)
            assert t[0] <= t[1]+1e-6 and y[0] <= y[1]+1e-6
            errors.append(max(max(abs(t-target)), max(abs(y-target_y))))
        assert all(finer < .7*coarser for coarser, finer in zip(errors, errors[1:]))
        assert errors[-1] < .003
    print("Spatial degree-two and degree-four energies, cone quadrature, "
          "sharp section endpoints and finite laminate enclosures verified.")


if __name__ == "__main__":
    verify_spatial_cubic_sections()
