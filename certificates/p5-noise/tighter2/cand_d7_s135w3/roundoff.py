"""Residual and truncation bounds for the polynomial conductivity calculation.

All checks refer to real symmetric binary64 stiffness coefficients stored in
the order 1xx, 1xy, 1yy, 2xx, 2xy, 2yy.  The xy stiffness multiplies Axy
once.  Residuals must be recomputed in binary64, including submatrices and
corrector coefficients from the generator.  The generator can solve its
systems using any method.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb, sqrt

import numpy as np


RHO = 533 / 1024
UNIT = 2.0 ** -53
ZERO = (0, 0, 0, 0, 0, 0)


def _up(x):
    return float(np.nextafter(float(x), np.inf))


def _down(x):
    return float(np.nextafter(float(x), -np.inf))


def _sum_pos(values):
    x = np.asarray(values, dtype=np.float64).ravel()
    if np.any(x < 0) or not np.all(np.isfinite(x)):
        raise ValueError("expected finite, nonnegative bounds")
    return _up(x.sum() * (1 + 4 * (len(x) + 1) * UNIT) + 2.0 ** -975)


@lru_cache(maxsize=None)
def _phase_weight(a, b, c, spin):
    """Upper bound for the maximum monomial on |s|+hypot(x,y)<=1."""
    h, n = b + c, a + b + c
    radial = Fraction(a**a * h**h, n**n)
    if spin or h == 0:
        return _up(radial)
    directional_sq = Fraction(b**b * c**c, h**h)
    return _up(_up(radial) * _up(sqrt(_up(directional_sq))))


def monomial_weights(exponents, spin=True):
    """Weights for [s0,z0+,z0-,s1,z1+,z1-], or [s0,x0,y0,s1,x1,y1]."""
    def phase(ab):
        return _phase_weight(*map(int, ab), spin)
    return np.fromiter((_up(phase(e[:3]) * phase(e[3:])) for e in exponents),
                       dtype=float, count=len(exponents))


def _frobenius_upper(batch):
    x = np.asarray(batch)
    if x.ndim != 3 or x.dtype not in (np.dtype("float64"), np.dtype("complex128")):
        raise ValueError("expected a batch of binary64 real or complex matrices")
    n = x.shape[1] * x.shape[2]
    sq = np.square(x.real)
    if np.iscomplexobj(x):
        sq += np.square(x.imag)
    norms = np.sqrt(sq.sum(axis=(1, 2)))
    if not np.all(np.isfinite(norms)):
        raise ValueError("nonfinite norm")
    return np.nextafter(norms * (1 + 8 * (n + 2) * UNIT)
                        + (n + 1) * 2.0 ** -485, np.inf)


def weighted_norm_sum(weights, matrices):
    """Return a padded sum of w_alpha ||M_alpha||_F for a degree or a chunk."""
    w = np.asarray(weights)
    norms = _frobenius_upper(matrices)
    if w.shape != norms.shape:
        raise ValueError("one weight per coefficient is required")
    return _sum_pos(np.nextafter(w * norms, np.inf))


def _poly_product(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            k = tuple(ix + jx for ix, jx in zip(i, j))
            out[k] = out.get(k, 0) + x * y
    return {k: v for k, v in out.items() if v != 0}


def cleared_polys(spin=True):
    """Exact dyadic h_j and D for K'=sum h_j C_j and K=K'/D."""
    all_d, all_n = [], []
    for start in (0, 3):
        def key(a, b, c):
            return (a, b, c, 0, 0, 0) if start == 0 else (0, 0, 0, a, b, c)
        square = {key(0, 1, 1): RHO**2} if spin else {
            key(0, 2, 0): RHO**2, key(0, 0, 2): RHO**2}
        d = {ZERO: 1, key(1, 0, 0): -2*RHO, key(2, 0, 0): RHO**2,
             **{k: -v for k, v in square.items()}}
        base = {ZERO: 1, key(2, 0, 0): -RHO**2, **square}
        dx = {key(0, 1, 0): RHO, key(0, 0, 1): RHO} if spin else {
            key(0, 1, 0): 2*RHO}
        dy = {key(0, 1, 0): -1j*RHO, key(0, 0, 1): 1j*RHO} if spin else {
            key(0, 0, 1): 2*RHO}
        all_d.append(d)
        all_n.append(({**base, **dx}, dy, {**base, **{k: -v for k, v in dx.items()}}))
    h = [_poly_product(p, all_d[1-i]) for i in range(2) for p in all_n[i]]
    return h, _poly_product(all_d[0], all_d[1])


def _poly_weight_by_degree(p, spin):
    keys = list(p)
    weights = monomial_weights(keys, spin)
    return np.asarray([_sum_pos([_up(w * _up(abs(p[k])))
                                for k, w in zip(keys, weights) if sum(k) == i])
                       for i in range(5)])


def _fro(matrix):
    return float(_frobenius_upper(np.ascontiguousarray(matrix[None]))[0])


def _gershgorin(a):
    # Taking the off-diagonal sum separately avoids subtraction from a row sum.
    d = np.diag(a)
    off = np.abs(a).copy()
    np.fill_diagonal(off, 0)
    off = np.nextafter(off.sum(axis=1) * (1 + 4 * (len(a) + 1) * UNIT)
                       + 2.0 ** -975, np.inf)
    return _down(np.min(d - off)), _up(np.max(d + off))


def _convolved_sum(a, b, order):
    return _sum_pos([_up(x*y) for k, x in enumerate(a)
                     for l, y in enumerate(b) if k+l <= order])


def residual_budget(coeff, vec_norm, res_norm, *, mode, out_norm=None,
                    res_output=None, spin=True, full_primal_vectors=False,
                    analytic_radius=0.995, gram_error=None, exact_ref_floor=None):
    """Validate grouped roundoff and tail for a single normalized conductivity.

    vec_norm[k], res_norm[k] are upper sums w_alpha times Frobenius norms of
    stored solution and recomputed equation residual coefficients at degree k.
    For mode='primal', pass also out_norm[k] for F, and res_output[k] for
    [D F - K'_mf X - K'_mm]. The primal equation residual is
    [K'_ff X + K'_fm]. For mode='inverse' it is [K' Y - D E], E=[0;I_2].
    The inverse has output E^T Y, so requires no second residual. Primal
    vec_norm normally counts just X. If the constant lower block I was included
    in V=[X;I], set full_primal_vectors=True.

    h_j contain the radial factor RHO^|beta|. All recorded monomial weights
    must omit further radial factors. The binary64 floating pencil and output
    work in units in which the constant common-medium reference is I. Multiply
    the reported normalized error by the physical reference conductivity for
    the primal, or its reciprocal for compliance in physical units.

    gram_error bounds the sum of six spectral-norm perturbations between the
    exact Gram pencil and the supplied double matrices. exact_ref_floor bounds
    its smallest eigenvalue for two identity phases. Set gram_error=0 for
    exact Gram coefficients. Reference Gershgorin bounds expect a whitened
    pencil as used in this experiment.
    """
    a = np.asarray(coeff)
    if (a.dtype != np.float64 or a.ndim != 3 or a.shape[0] != 6
            or a.shape[1] != a.shape[2] or a.shape[1] < 3
            or not np.array_equal(a, a.transpose(0, 2, 1))):
        raise ValueError("expected six symmetric square real binary64 matrices")
    if mode not in ("primal", "inverse") or not (RHO < analytic_radius <= 1):
        raise ValueError("check mode and analytic radius")
    if gram_error is None or gram_error < 0 or exact_ref_floor is None or exact_ref_floor <= 0:
        raise ValueError("exact-pencil comparison bounds are required")
    v = np.asarray(vec_norm, dtype=float).copy()
    r = np.asarray(res_norm, dtype=float)
    if v.shape != r.shape or v.ndim != 1:
        raise ValueError("incompatible degree arrays")
    n = a.shape[1]
    degree = len(v) - 1
    if mode == "primal" and not full_primal_vectors:
        v[0] = _up(v[0] + _up(sqrt(2)))
    if mode == "primal":
        f = np.asarray(out_norm, dtype=float)
        s = np.asarray(res_output, dtype=float)
        if f.shape != v.shape or s.shape != v.shape:
            raise ValueError("primal output degree arrays are required")
    else:
        f = np.array([_up(sqrt(2))])
    h, den = cleared_polys(spin)
    wh = np.stack([_poly_weight_by_degree(p, spin) for p in h])
    wd = _poly_weight_by_degree(den, spin)
    cn = np.asarray([_fro(m) for m in a])
    # Include all beta, covering separately rounded K0 as well as W_{>0}.
    size_kv = _sum_pos([_up(c * _convolved_sum(poly, v, degree))
                        for c, poly in zip(cn, wh)])
    size_df = _convolved_sum(wd, f, degree)
    longest = max(len(den), *(len(p) for p in h))
    # A scalar path in a grouped product consists of a sum of <= longest
    # scaled vectors, a length-n complex dot, <= 6 matrices, and the residual
    # subtraction. The factor 64 covers four-real-product complex multiply,
    # separate real/imaginary BLAS sums, duplicate groups, and K0 assembly.
    op = 64 * (n + longest + len(h) + 24)
    gamma = _up(op * UNIT / (1 - op * UNIT))
    # Additive guard for flushed subnormals in binary64 operations.
    tiny = _up(2.0**-970 * (1+n+longest+comb(degree+6, 6))**3
               * (1 + _sum_pos(cn)) * (1 + _sum_pos(wh))
               * (1 + _sum_pos(v)) * (1 + _sum_pos(f)))
    round_kv = _up(gamma * size_kv + tiny)
    round_full = _up(gamma * (size_kv + size_df) + tiny)
    clear_r = _sum_pos([_sum_pos(r), round_kv if mode == "primal" else round_full])
    clear_s = _sum_pos([_sum_pos(s), round_full]) if mode == "primal" else 0.
    base = a[0] + a[2] + a[3] + a[5]
    base_err = _up(16 * UNIT * _sum_pos(cn) + tiny)
    floor, _ = _gershgorin(base)
    floor_ff, top_ff = _gershgorin(base[:-2, :-2])
    _, top_mm = _gershgorin(base[-2:, -2:])
    floor = _down(floor - base_err)
    floor_ff = _down(floor_ff - base_err)
    top_ff = _up(top_ff + base_err)
    top_mm = _up(top_mm + base_err)
    cross = _up(_fro(base[-2:, :-2]) + base_err)
    if min(floor, floor_ff) <= 0:
        raise ValueError("the reference pencil needs a sharper eigenvalue bound")
    if gram_error > 0:
        low_phase = _down((1-analytic_radius)/(1+analytic_radius))
        if low_phase <= 0:
            raise ValueError("positive disk radius margin is required for perturbed Grams")
        margin = _down(low_phase * exact_ref_floor - gram_error/low_phase)
        if margin <= 0:
            raise ValueError("the supplied gap does not certify a passive pencil on this disk")
    else:
        margin = 0.0 if analytic_radius == 1 else _down(
            (1-analytic_radius)/(1+analytic_radius) * exact_ref_floor)
    rr = RHO / analytic_radius
    inv_d = (1-RHO)**-4
    inv_coef = inv_d * (1+rr)/(1-rr)
    if mode == "primal":
        cross_coef = cross + 2*rr/(1-rr)*sqrt(top_mm*top_ff)
        low_error = inv_d * clear_s + cross_coef * inv_coef/floor_ff * clear_r
        center = top_mm
    else:
        low_error = inv_coef/floor * clear_r
        center = 1/floor
    tail = 2*center * rr**(degree+1)/(1-rr)
    # All final formulas above involve fewer than 3*degree+100 rounded scalar
    # relative operations away from zero. rr and 1-rr are well separated for
    # a useful Taylor bound. Evaluate an outward adjustment accounting for the
    # relative condition of 1-rr.
    guard = _up(1 + 32*(degree+100)*UNIT/(1-rr))
    return {"degree": degree, "round_kv": round_kv, "round_full": round_full,
            "cleared_r": clear_r, "cleared_s": clear_s, "disk_margin": margin,
            "low_order": _up(guard*low_error), "tail": _up(guard*tail),
            "total": _up(guard*(low_error+tail)), "base_floor": floor,
            "weighted_kv": size_kv, "weighted_df": size_df}


def check_recorded(model_file, polynomial_file, *, gram_error=None,
                   ref_floor=None, analytic_radius=0.995):
    """Check homogeneous degree summaries recorded by coefficients.py."""
    with np.load(model_file) as model, np.load(polynomial_file) as p:
        if float(p["rho"]) != RHO or float(p["c"]) != (1-RHO)/(1+RHO):
            raise ValueError("unexpected model normalization")
        if gram_error is None:
            gram_error = float(model["coefficient_radius"])
        if ref_floor is None:
            ref_floor = float(model["reference_lower"])
        exp = p["exp"]
        degree = len(p["vec_norm"])-1
        if (np.any(exp < 0) or np.any(exp.sum(axis=1) > degree)
                or len(exp) != comb(degree+6, 6)
                or len(np.unique(exp, axis=0)) != len(exp)):
            raise ValueError("the coefficient index set is incomplete")
        # Compare the generator's nonnegative floating weights to independent
        # rational upper estimates. Its norms use sqrt(sum(abs(z)**2)).
        # A factor of two allows replacing complex moduli by maximum real or
        # imaginary components. Extra padding covers all summation depths.
        used_weights = np.ones(len(exp))
        for off in (0, 3):
            a, b = exp[:, off], exp[:, off+1]+exp[:, off+2]
            n = np.maximum(a+b, 1)
            used_weights *= (a/n)**a * (b/n)**b
        ratio = _up(np.max(monomial_weights(exp) / used_weights))
        wpad = _up(2 * ratio * (1+32*(len(exp)+model["coeff"].shape[1])*UNIT))
        def inflate(values):
            return np.nextafter(values*wpad+2.0**-395, np.inf)
        inverse = bool(p["inverse"])
        result = residual_budget(
            model["coeff"], inflate(p["vec_norm"]), inflate(p["res_norm"]),
            mode="inverse" if inverse else "primal",
            out_norm=inflate(p["out_norm"]), res_output=inflate(p["res_output"]),
            full_primal_vectors=True, gram_error=gram_error,
            exact_ref_floor=ref_floor, analytic_radius=analytic_radius)
        # pack() takes the symmetric part, which contracts the spectral error
        # for real evaluated matrices. Signs and index permutations in
        # dual_coeff() are exact. Include rounding of pack, the binary64 scale,
        # and the final physical multiplication.
        c = _up(Fraction(491, 1557))
        stored_round = _up(32*UNIT*c*_sum_pos(inflate(p["out_norm"])))
        result.update(physical_low=_up(c*result["low_order"]+stored_round),
                      physical_tail=_up(c*result["tail"]),
                      physical_total=_up(c*result["total"]+stored_round),
                      analytic_radius=analytic_radius, weight_ratio=ratio,
                      norm_inflation=wpad, stored_round=stored_round)
        return result


if __name__ == "__main__":
    import argparse
    import json
    p = argparse.ArgumentParser()
    p.add_argument("model")
    p.add_argument("polynomial")
    p.add_argument("--gram-error", type=float)
    p.add_argument("--reference-floor", type=float)
    p.add_argument("--analytic-radius", type=float, default=0.995)
    args = p.parse_args()
    print(json.dumps(check_recorded(args.model, args.polynomial,
                                    gram_error=args.gram_error,
                                    ref_floor=args.reference_floor,
                                    analytic_radius=args.analytic_radius),
                     indent=2))
