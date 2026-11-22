"""Homogeneous Taylor coefficients of the response of a finite energy pencil.

The six exponents index (s1, u1, conjugate(u1), s2, u2, conjugate(u2)).
Each coefficient already includes its power of RHO. The degree summaries
let roundoff.py bound the accuracy of the returned matrix polynomial.
"""
import argparse
from math import comb

import numpy as np
from scipy import linalg


RHO = 533 / 1024
C = (1 - RHO) / (1 + RHO)
ZERO = (0,) * 6


def exponents_of_degree(degree, variables):
    if variables == 1:
        yield (degree,)
        return
    for first in range(degree + 1):
        for rest in exponents_of_degree(degree - first, variables - 1):
            yield (first,) + rest


def add(left, right, multiplier=1):
    result = dict(left)
    for power, value in right.items():
        result[power] = result.get(power, 0) + multiplier * value
    return {k: v for k, v in result.items() if v != 0}


def multiply(left, right):
    result = {}
    for power_a, a in left.items():
        for power_b, b in right.items():
            power = tuple(i + j for i, j in zip(power_a, power_b))
            result[power] = result.get(power, 0) + a * b
    return {k: v for k, v in result.items() if v != 0}


def pencils():
    """Scalar weights in D K and the common denominator D of the two phases."""
    one = {ZERO: 1}
    numerators = []
    denominators = []
    for start in (0, 3):
        s, u, v = [
            {tuple(int(i == j) for i in range(6)): RHO}
            for j in (start, start + 1, start + 2)
        ]
        determinant = add(multiply(s, s), multiply(u, v), -1)
        denominators.append(add(add(one, s, -2), determinant))
        trace_part = add(one, determinant, -1)
        diagonal_difference = add(u, v)
        off_diagonal = {k: -1j * w for k, w in add(u, v, -1).items()}
        numerators.append((add(trace_part, diagonal_difference), off_diagonal,
                           add(trace_part, diagonal_difference, -1)))

    weights = [multiply(entry, denominators[1 - phase])
               for phase, group in enumerate(numerators) for entry in group]
    return weights, multiply(denominators[0], denominators[1])


def monomial_weight(exponents):
    """Maximum modulus of each monomial when |s_i| + |u_i| <= 1."""
    result = np.ones(len(exponents))
    for start in (0, 3):
        s_power = exponents[:, start]
        radial_power = exponents[:, start + 1] + exponents[:, start + 2]
        total = np.maximum(s_power + radial_power, 1)
        result *= (s_power / total)**s_power * (radial_power / total)**radial_power
    return result


def weighted_norms(matrices, weights):
    return np.sum(np.sqrt((np.abs(matrices)**2).sum(axis=(-1, -2))) * weights)


def compute(raw, degree, inv=False, batch=512, gpu=False):
    """Solve the cleared energy equations and record their coefficient residuals.

    The last two coordinates of the pencil prescribe the mean field. For
    the Schur complement, fix the macro block of the trial matrix at I and
    solve only the fluctuation equations. For the inverse response, load
    the macro coordinates and read their solution.
    """
    matrix_weights, denominator = pencils()
    exponents = np.array([p for k in range(degree + 1) for p in exponents_of_degree(k, 6)],
                         dtype=np.int16)
    # Mixed-radix keys identify exactly the predecessors alpha-beta.
    radix = (degree + 1)**np.arange(6, dtype=np.int64)
    keys = exponents @ radix
    sort_order = np.argsort(keys)
    sorted_keys = keys[sort_order]
    weights = monomial_weight(exponents)
    size = raw.shape[1]
    n_fluctuation = size - 2
    reference = raw[[0, 2, 3, 5]].sum(axis=0)
    solve_matrix = reference if inv else reference[:n_fluctuation, :n_fluctuation]
    factor = linalg.cho_factor(solve_matrix)
    inverse_reference = linalg.cho_solve(factor, np.eye(len(solve_matrix)))

    to_device, to_host = np.asarray, np.asarray
    if gpu:
        import cupy as cp
        to_device, to_host = cp.asarray, cp.asnumpy
    matrices = [to_device(part.astype(complex)) for part in raw]

    solution = np.zeros((len(exponents), size, 2), complex)
    response = np.zeros((len(exponents), 2, 2), complex)
    higher_weights = [{k: v for k, v in group.items() if k != ZERO}
                      for group in matrix_weights]
    higher_den = {k: v for k, v in denominator.items() if k != ZERO}
    shifts = sorted(set(higher_den).union(*(set(group) for group in higher_weights)))
    equation_residual = np.zeros(degree + 1)
    response_residual = np.zeros(degree + 1)
    solution_norm = np.zeros(degree + 1)
    response_norm = np.zeros(degree + 1)
    degrees = exponents.sum(axis=1)

    for k in range(degree + 1):
        in_degree = np.flatnonzero(degrees == k)
        for start in range(0, len(in_degree), batch):
            rows = in_degree[start:start + batch]
            count = len(rows)
            predecessors = {}
            for power in shifts:
                if sum(power) > k:
                    continue
                shift = np.asarray(power)
                matching = np.flatnonzero(np.all(exponents[rows] >= shift, axis=1))
                if len(matching):
                    previous_keys = keys[rows[matching]] - shift @ radix
                    previous = sort_order[np.searchsorted(sorted_keys, previous_keys)]
                    predecessors[power] = (matching, previous)

            # Nonconstant contributions to [D K V]_alpha. Combine the
            # scalar weights first, so each stiffness matrix is applied once.
            remainder = to_device(np.zeros((size, 2 * count), complex))
            for j, group in enumerate(higher_weights):
                combined = np.zeros((count, size, 2), complex)
                for power, value in group.items():
                    if power in predecessors:
                        matching, previous = predecessors[power]
                        combined[matching] += value * solution[previous]
                packed = np.ascontiguousarray(combined.transpose(1, 0, 2)).reshape(size, 2 * count)
                remainder += matrices[j] @ to_device(packed)
            remainder = to_host(remainder)

            if inv:
                macro_load = np.zeros((count, 2, 2), complex)
                macro_load[:, 0, 0] = macro_load[:, 1, 1] = [
                    denominator.get(tuple(p), 0) for p in exponents[rows]
                ]
                rhs = -remainder.copy()
                rhs[-2:] += macro_load.transpose(1, 0, 2).reshape(2, 2 * count)
                current = inverse_reference @ rhs
            else:
                rhs = -remainder[:n_fluctuation].copy()
                if k == 0:
                    rhs -= reference[:n_fluctuation, -2:]
                current = np.zeros((size, 2 * count), complex)
                current[:n_fluctuation] = inverse_reference @ rhs
                if k == 0:
                    current[-2:] = np.eye(2)

            solution[rows] = current.reshape(size, count, 2).transpose(1, 0, 2)
            trial = solution[rows]
            weight = weights[rows]
            residual = (remainder + reference @ current).reshape(size, count, 2).transpose(1, 0, 2)
            if inv:
                residual[:, -2:] -= macro_load
                equation_residual[k] += weighted_norms(residual, weight)
                response[rows] = trial[:, -2:]
            else:
                equation_residual[k] += weighted_norms(residual[:, :n_fluctuation], weight)
                numerator = residual[:, -2:].copy()
                # The macro reaction is D times the Schur complement.
                earlier_response = np.zeros_like(numerator)
                for power, value in higher_den.items():
                    if power in predecessors:
                        matching, previous = predecessors[power]
                        earlier_response[matching] += value * response[previous]
                response[rows] = numerator - earlier_response
                response_residual[k] += weighted_norms(
                    numerator - (response[rows] + earlier_response), weight
                )
            solution_norm[k] += weighted_norms(trial, weight)
            response_norm[k] += weighted_norms(response[rows], weight)

        if k in (6, 10, 13, degree):
            print("order", k, "count", comb(k + 5, 5), "weighted solution norm",
                  solution_norm[k], "residual", equation_residual[k], flush=True)
    return dict(exp=exponents, full=response, vec_norm=solution_norm, out_norm=response_norm,
                res_norm=equation_residual, res_output=response_residual, rho=RHO, c=C,
                inverse=int(inv), stiff_frob=np.linalg.norm(raw, axis=(1, 2)),
                ref_extrema=linalg.eigvalsh(reference)[[0, -1]], rank=size)


def dual_coeff(exponents, matrix):
    sign = (-1.)**(exponents[:, 0] + exponents[:, 3])
    # Rotating the inverse interchanges its diagonals and negates its off-diagonals.
    rotated = matrix[:, ::-1, ::-1].copy()
    rotated[:, 0, 1] *= -1
    rotated[:, 1, 0] *= -1
    return sign[:, None, None] * rotated


def pack(matrix):
    off_diagonal = (matrix[:, 0, 1] + matrix[:, 1, 0]) / 2
    return np.stack((matrix[:, 0, 0], off_diagonal, matrix[:, 1, 1]), axis=1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("model")
    parser.add_argument("out")
    parser.add_argument("--degree", type=int, default=15)
    parser.add_argument("--inverse", action="store_true")
    parser.add_argument("--batch", type=int, default=512)
    parser.add_argument("--gpu", action="store_true")
    args = parser.parse_args()
    data = compute(np.load(args.model)["coeff"], args.degree, args.inverse, args.batch, args.gpu)
    matrix = data.pop("full")
    if args.inverse:
        matrix = dual_coeff(data["exp"], matrix)
    np.savez(args.out, coeff=pack(matrix) * C, **data)
