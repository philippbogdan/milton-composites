"""Compute Fourier radii for the square-periodic inclusion in DILUTE_ANNULUS.md."""

import argparse

import numpy as np


def lattice_coefficients(count):
    """Laurent coefficients G_(4j) of the square-lattice zeta kernel."""
    rows = np.arange(1, 26)
    g4 = np.pi**4 / 45 + (16 * np.pi**4 / 3) * np.sum(
        rows**3 / np.expm1(2 * np.pi * rows)
    )
    # The Laurent recurrence follows from the differential equation for wp.
    c = [0.0, 3 * g4]
    for j in range(2, count + 1):
        convolution = sum(c[k] * c[j - k] for k in range(1, j))
        c.append(6 * convolution / ((4 * j - 2) * (4 * j - 3) - 12))
    return np.array(c[1:]) / (4 * np.arange(1, count + 1) - 1)


def boundary_matrix(fraction, profile, nodes, lattice):
    """Pull back equation (5) to the two contours. Its action is M @ conj(p)."""
    a = profile[0]
    outer, inner = np.split(profile[1:], 2)
    modes = 4 * np.arange(1, len(outer) + 1)
    theta = 2 * np.pi * np.arange(nodes) / nodes
    cosine = np.cos(np.outer(modes, theta))
    sine = np.sin(np.outer(modes, theta))
    radii = np.array([1 + outer @ cosine, a + inner @ cosine])
    slopes = -np.array([(modes * outer) @ sine, (modes * inner) @ sine])
    area = np.pi * (1 - a * a + (outer @ outer - inner @ inner) / 2)
    if a <= np.abs(inner).sum() or 1 - a <= np.abs(outer - inner).sum():
        raise ValueError("The Fourier radius bounds require separated positive radii.")
    delta = np.sqrt(fraction / area)
    if 2 * delta * (1 + np.abs(outer).sum()) >= 1:
        raise ValueError("The inclusion diameter bound exceeds this lattice expansion's radius.")

    z = (radii * np.exp(1j * theta)).ravel()
    tangent = ((slopes + 1j * radii) * np.exp(1j * theta)).ravel()
    orientation = np.repeat([1, -1], nodes)
    difference = z[None, :] - z[:, None]
    smooth = -delta**4 * difference**3 * np.polynomial.polynomial.polyval(
        (delta * difference) ** 4, lattice
    )

    # Subtract the target density in the singular Cauchy integral. The diagonal
    # of the regularized integrand is the angular derivative of the density.
    np.fill_diagonal(difference, 1)
    matrix = (orientation * tangent)[None, :] / difference
    diagonal = np.diag_indices_from(matrix)
    matrix[diagonal] -= matrix.sum(axis=1)
    offsets = np.arange(nodes)
    derivative_column = np.fft.ifft(1j * np.fft.fftfreq(nodes, d=1 / nodes))
    derivative = derivative_column[(offsets[:, None] - offsets[None, :]) % nodes]
    matrix[:nodes, :nodes] += derivative
    matrix[nodes:, nodes:] -= derivative
    matrix /= 1j * nodes
    matrix[diagonal] += 1
    matrix *= (tangent.conj() / tangent)[None, :]
    matrix += smooth * (orientation * tangent.conj())[None, :] / (1j * nodes)
    return matrix, cosine, delta, z, tangent, orientation


def circle_jacobian(a, count):
    """Derivative in the mean inner radius and in the two sets of Fourier radii."""
    jacobian = np.zeros((1 + 2 * count, 1 + 2 * count))
    jacobian[0, 0] = 2 * a
    for j in range(count):
        n = 4 * (j + 1)
        b = a**n
        field = np.array([
            [-(n + 1) * a**2, (n + 1) * a * b],
            [-(n - 1) * b / a**2, (n - 1) / a],
        ])
        indices = [1 + j, 1 + j + count]
        jacobian[np.ix_(indices, indices)] = np.array([[1, b], [b, 1]]) @ field
    return jacobian


def twice_applied_to_one(matrix, nodes):
    first = matrix.sum(axis=1)
    return np.einsum("ij,j->i", matrix, first.conj()).reshape(2, nodes)


def compute_profile(fraction, ratio, count, nodes):
    profile = np.zeros(1 + 2 * count)
    profile[0] = np.sqrt(ratio)
    jacobian = circle_jacobian(profile[0], count)
    lattice = lattice_coefficients(32)
    for _ in range(80):
        matrix, cosine, delta, z, tangent, orientation = boundary_matrix(
            fraction, profile, nodes, lattice
        )
        w = twice_applied_to_one(matrix, nodes)
        harmonics = 2 * w.real @ cosine.T / nodes
        residual = np.r_[w[0].real.mean() - ratio, harmonics.ravel()]
        if np.max(np.abs(residual)) < 1.5e-14:
            break
        profile -= np.linalg.solve(jacobian, residual)
    else:
        raise RuntimeError("The boundary equation iteration did not converge.")

    # Compute the effective permittivity from the even part of the full boundary
    # resolvent. The odd part averages to zero by quarter-turn symmetry.
    t = (28 + 4j) / 25
    operator = np.eye(2 * nodes) - t**2 * (matrix @ matrix.conj())
    field = np.linalg.solve(operator, np.ones(2 * nodes))
    integral = delta**2 * np.pi * np.sum(z.conj() * field * tangent * orientation)
    p = t * integral / (1j * nodes)
    effective = (1 + 1j) * (1 + p) / (1 - p)

    refined_matrix, *_ = boundary_matrix(
        fraction, profile, 2 * nodes, lattice_coefficients(44)
    )
    trace_error = np.max(np.abs(twice_applied_to_one(refined_matrix, 2 * nodes) - ratio))
    return delta, profile, effective, trace_error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fraction", type=float, default=0.25)
    parser.add_argument("--ratio", type=float, help="disk core to middle cumulative area ratio")
    parser.add_argument("--modes", type=int, default=8, help="number of cosine modes per curve")
    parser.add_argument("--nodes", type=int, default=144, help="quadrature nodes per curve")
    args = parser.parse_args()
    ratio = 65 / 96 - 5 * args.fraction / 6 if args.ratio is None else args.ratio
    if not (0 < args.fraction < 1 and 0 < ratio < 1 - args.fraction):
        parser.error("Choose a positive area fraction and ratio with sum below one.")
    if args.modes < 1 or args.nodes <= 8 * args.modes:
        parser.error("Use at least one mode and more than eight nodes per mode.")
    delta, profile, effective, trace_error = compute_profile(
        args.fraction, ratio, args.modes, args.nodes
    )
    print(f"f = {args.fraction:.14g}   r = {ratio:.14g}")
    print(f"delta = {delta:.14g}   a = {profile[0]:.14g}")
    print("harmonic           outer radius            inner radius")
    outer, inner = np.split(profile[1:], 2)
    for j, (u, v) in enumerate(zip(outer, inner), start=1):
        print(f"{4*j:8d}   {u: .14e}   {v: .14e}")
    print(f"Refined sampled max |W-r| = {trace_error:.4g}")
    print(f"Effective permittivity at the fixed phases = {effective:.14g}")


if __name__ == "__main__":
    main()
