"""Enclose the exact conforming FE stiffness matrices of a stored nodal basis.

All nodal coefficients are interpreted as their exact binary64 values. Only
their trial-space membership matters. The snapshot solves and SVD do not
enter the error estimate. Run this module on a certified model to recompute
the enclosure from its basis and the mesh parameters stored in the npz.
"""
import argparse

import numpy as np


U = 2.0**-53


def shape_derivatives():
    """3 times the reference P2 derivatives at the three degree-2 nodes."""
    dl = np.array([[-1, -1], [1, 0], [0, 1]], dtype=np.int64)
    derivatives = []
    for q in range(3):
        # 6 times the barycentric coordinates, a permutation of (4,1,1).
        lam6 = np.ones((3, 1), dtype=np.int64)
        lam6[q] = 4
        vertices = (2 * lam6 - 3) * dl
        edges = 2 * (lam6 * dl[[1, 2, 0]] + lam6[[1, 2, 0]] * dl)
        derivatives.append(np.concatenate((vertices, edges)))
    return np.asarray(derivatives)


def upper_frobenius(array):
    """A deliberately rounded-up Frobenius norm for bounded binary64 data."""
    if array.size > 10**9 or np.max(np.abs(array), initial=0.) > 1.e140:
        raise ValueError("array outside the summation bound")
    # The naive sum of n nonnegative squares costs at most gamma_(n+2)
    # in relative roundoff. The floor covers every underflowed square.
    return 1.000001 * np.sqrt(np.sum(array * array)) + 1.e-140


def certified_coeff(basis, levels, radial, angular):
    """Return the six coefficient centres and their operator-norm radii."""
    from cell import mesh

    jac, vertices, phase, count = mesh(levels, radial, angular)
    scale = 20 * 2**levels * radial * angular
    if scale >= 2**44 or not np.isfinite(basis).all():
        raise ValueError("invalid scale or basis")
    # mesh computed each Jacobian entry from one signed integer divided by
    # scale. Multiplication back and rounding recovers that integer exactly:
    # (2u+u^2)*scale < 1/2 under the scale bound.
    edge = np.rint(jac * scale).astype(np.int64)
    if np.max(np.abs(edge)) > scale:
        raise ValueError("unexpected edge length")
    x1, y1 = edge[:, 0].T
    x2, y2 = edge[:, 1].T
    # Python integers keep the determinant exact on the deepest corner mesh.
    determinant = np.array([int(x)*int(v)-int(y)*int(w)
                            for x, y, w, v in zip(x1, y1, x2, y2)])
    if np.any(determinant == 0):
        raise ValueError("singular element")
    determinant = determinant.astype(np.float64)
    divisor = np.sqrt(54. * np.abs(determinant))
    mean_weights = 3. * determinant / scale
    d = basis.shape[1]
    if basis.shape[0] != count+1 or not np.array_equal(basis[-2:, -2:], np.eye(2)):
        raise ValueError("unexpected basis layout")
    if np.any(basis[-2:, :-2]) or np.any(basis[:-2, -2:]):
        raise ValueError("unexpected macroscopic columns")
    nodal = np.zeros((count, d))
    nodal[1:] = basis[:-2]
    # The shape-function derivative stencils sum exactly to zero. Subtracting
    # a single nodal value avoids loss from the absolute potential level.
    local = nodal[vertices] - nodal[vertices[:, :1]]
    abs_local = np.abs(local)
    fields = [[], []]
    magnitude_norms = [[], []]
    for deriv in shape_derivatives():
        gx = y2[:, None] * deriv[:, 0] - y1[:, None] * deriv[:, 1]
        gy = x1[:, None] * deriv[:, 1] - x2[:, None] * deriv[:, 0]
        for axis, stencil in enumerate((gx, gy)):
            numerator = np.einsum("tj,tjk->tk", stencil, local, optimize=False)
            magnitude = np.einsum("tj,tjk->tk", np.abs(stencil), abs_local, optimize=False)
            numerator[:, d-2+axis] = mean_weights
            magnitude[:, d-2+axis] = np.abs(mean_weights)
            fields[axis].append(numerator / divisor[:, None])
            magnitude_norms[axis].append(upper_frobenius(magnitude / divisor[:, None]))
    # 64u covers the nodal subtraction, six-term integer-stencil dot
    # product, determinant conversion, scaling and square root, and the
    # same operations used for the nonnegative majorant. Summing the three
    # norms bounds their stacked Euclidean norm without further squaring.
    grad_err = [64*U * sum(a) + 1.e-140 for a in magnitude_norms]
    field_x, field_y = [np.concatenate(g) for g in fields]
    kinds = np.tile(phase, 3)
    centres, radii = [], []
    for kind in range(2):
        x, y = field_x[kinds==kind], field_y[kinds==kind]
        xn, yn = upper_frobenius(x), upper_frobenius(y)
        xe, ye = grad_err
        if len(x) >= 10**8:
            raise ValueError("quadrature row count outside the dot-product bound")
        # A Gram projection error costs ||delta X||_F ||Y||_F etc.
        # A binary64 row dot (also with FMA) costs at most gamma_(2n+2)
        # times its sum of absolute terms. Frobenius Cauchy-Schwarz gives
        # the same bound in operator norm using ||X||_F ||Y||_F. The
        # factor below includes the xy sum and final symmetrization.
        round_factor = (4 * len(x) + 24) * U
        def product_radius(an, ae, bn, be):
            return 1.000001*(ae*bn + an*be + ae*be + round_factor*an*bn) + 1.e-140
        xy = x.T @ y
        for m, r in ((x.T@x, product_radius(xn,xe,xn,xe)),
                     (xy+xy.T, 2*product_radius(xn,xe,yn,ye)),
                     (y.T@y, product_radius(yn,ye,yn,ye))):
            centres.append((m+m.T)*.5)
            radii.append(r)
    return np.array(centres), np.array(radii)


def error_constants(coeff, radii):
    """Absolute, uniform enclosure for Schur complements on .1I <= A <= I."""
    indices = [0, 2, 3, 5]
    identity = coeff[indices].sum(axis=0)
    # Gamma-bound the short construction of identity and its Gershgorin
    # row sums. This assembly allowance uses sums before cancellation.
    entries = np.abs(coeff[indices]).sum(axis=0).sum(axis=1).max()
    allowance = (4*len(identity)+40)*U*max(entries, 1.)
    gersh = np.min(2*np.diag(identity)-np.abs(identity).sum(axis=1))
    reference_lower = gersh - 1.000001*radii[indices].sum() - allowance
    if reference_lower <= 0:
        raise ValueError("Gershgorin reference test failed")
    perturb = 1.000001*radii.sum()
    relative = 10.00001 * perturb/reference_lower
    if relative >= .5:
        raise ValueError("relative error outside the inversion bound")
    return dict(coefficient_radius=perturb, reference_lower=reference_lower,
                relative_error=relative, effective_error=1.000001*relative/(1-relative))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("model")
    args = parser.parse_args()
    archive = np.load(args.model)
    coeff, radii = certified_coeff(archive["basis"], *[int(archive[k]) for k in
                                  ("levels", "radial", "angular")])
    # Hardware may use differently ordered BLAS sums. Enclose the archived
    # centres with the independent recomputation and a Frobenius allowance.
    discrepancy = [upper_frobenius(a-b) for a,b in zip(coeff, archive["coeff"])]
    radii += 1.000001*np.array(discrepancy)
    constants = error_constants(archive["coeff"], radii)
    print("recomputed per-matrix operator-norm radii", radii)
    print("uniform constants for the archived reduced matrices", constants)
