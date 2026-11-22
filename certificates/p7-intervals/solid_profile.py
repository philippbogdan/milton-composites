"""Compute square-periodic solid profiles by Fourier collocation of the boundary equation."""

import argparse

import numpy as np

from annulus_profile import lattice_coefficients


class BoundaryGrid:
    def __init__(self, fraction, modes, nodes, lattice_terms):
        self.delta = np.sqrt(fraction / np.pi)
        self.nodes = nodes
        theta = 2*np.pi*np.arange(nodes)/nodes
        self.w = np.exp(1j*theta)
        self.harmonics = 4*np.arange(modes+1)
        self.cosines = np.cos(np.outer(theta, self.harmonics))
        # The logarithmic derivative w d/dw acting on the cosine columns.
        self.log_derivatives = 1j*self.harmonics*np.sin(np.outer(theta, self.harmonics))
        self.frequencies = np.fft.fftfreq(nodes, d=1/nodes)
        indices = np.arange(nodes)
        offsets = (indices[:, None]-indices[None, :]) % nodes
        self.derivative = np.fft.ifft(1j*self.frequencies)[offsets]
        # Sum the four nearest poles exactly in the regular zeta kernel.
        self.lattice = np.diff(lattice_coefficients(lattice_terms), prepend=0)

    def differentiate(self, field):
        return np.fft.ifft(self.frequencies*np.fft.fft(field))

    def pack_trace(self, field):
        values = 2*self.cosines[:, :-1].T @ field.real / self.nodes
        values[0] /= 2
        return values

    def evaluate(self, coefficients, ratio, jacobian=False):
        radius = self.cosines @ coefficients
        position = self.w*radius
        tangent = self.w*(radius + self.log_derivatives @ coefficients)
        dz = 1j*tangent
        if radius.min() <= 0 or self.delta*max(abs(position.real).max(), abs(position.imag).max()) >= 0.5:
            raise ValueError("The radial graph must enclose the origin and lie inside the cell.")
        difference = position[None, :]-position[:, None]
        p = self.delta*difference
        if abs(p).max() >= 1:
            raise ValueError("The lattice expansion requires a diameter below one cell width.")
        fourth = p**4
        smooth = -self.delta*p**3*np.polynomial.polynomial.polyval(fourth, self.lattice)/(1-fourth)
        # Subtract the target density before applying the periodic trapezoid rule.
        np.fill_diagonal(difference, 1)
        cauchy = dz[None, :]/difference
        diag = np.diag_indices(self.nodes)
        cauchy[diag] -= cauchy.sum(axis=1)
        cauchy = (cauchy+self.derivative+smooth*dz[None, :])/(1j*self.nodes)
        cauchy[diag] += 1
        multiplier = dz.conj()/dz
        first = cauchy @ multiplier
        second = cauchy @ (multiplier*first.conj())
        area = coefficients[0]**2 + coefficients[1:] @ coefficients[1:]/2
        residual = np.r_[area-1, self.pack_trace(second)]
        residual[1] -= ratio
        if not jacobian:
            return residual, second

        def source(trace):
            factor = radius*trace.conj()/tangent
            leading = 2*factor/tangent
            lower = 2*self.differentiate(factor)/tangent
            return leading[:, None]*self.log_derivatives + lower[:, None]*self.cosines

        first_change = cauchy @ source(np.ones_like(first))
        field_change = cauchy @ (source(first)+multiplier[:, None]*first_change.conj())
        material = self.w*self.differentiate(second)/tangent
        field_change += material[:, None]*self.cosines
        matrix = np.vstack((np.r_[2*coefficients[0], coefficients[1:]],
                            self.pack_trace(field_change)))
        return residual, matrix


def compute_profile(fraction, ratio, modes, nodes):
    grid = BoundaryGrid(fraction, modes, nodes, 32)
    start = min(ratio, 0.03)
    stages = 1+int(np.ceil((ratio-start)/0.07))
    coefficients = np.zeros(modes+1)
    coefficients[1] = np.sqrt(start/3)
    coefficients[0] = np.sqrt(1-coefficients[1]**2/2)
    for target in np.linspace(start, ratio, stages):
        for _ in range(25):
            residual, jacobian = grid.evaluate(coefficients, target, jacobian=True)
            error = abs(residual).max()
            if error < 2e-14:
                break
            correction = np.linalg.solve(jacobian, residual)
            for level in range(20):
                trial = coefficients - correction*2.0**(-level)
                try:
                    trial_residual, _ = grid.evaluate(trial, target)
                except ValueError:
                    continue
                if abs(trial_residual).max() < error:
                    coefficients = trial
                    break
            else:
                raise RuntimeError("The damped Newton step failed to reduce the residual.")
        else:
            raise RuntimeError("The projected boundary equation did not converge.")

    # Normalize the mean radius to one and restore the exact target area
    # for the finite Fourier shape.
    harmonics = coefficients[1:]/coefficients[0]
    mean_square = 1 + harmonics @ harmonics/2
    normalized = np.r_[1.0, harmonics]/np.sqrt(mean_square)
    refined = BoundaryGrid(fraction, modes, 2*nodes, 44)
    _, field = refined.evaluate(normalized, ratio)
    radii = refined.delta*(refined.cosines @ normalized)
    return grid.delta/np.sqrt(mean_square), harmonics, radii, abs(field-ratio).max()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fraction", type=float, default=0.25)
    parser.add_argument("--ratio", type=float, default=15/32)
    parser.add_argument("--modes", type=int, default=64)
    parser.add_argument("--nodes", type=int, default=768)
    args = parser.parse_args()
    if not 0 < args.fraction < 1 or not 0 < args.ratio < 1-args.fraction:
        parser.error("A genuine disk requires 0 < fraction < 1 and 0 < ratio < 1-fraction.")
    if args.modes < 2 or args.nodes < 8*args.modes+4 or args.nodes % 4:
        parser.error("Use at least two modes and a multiple of four nodes above 8*modes.")
    delta, harmonics, radii, residual = compute_profile(args.fraction, args.ratio, args.modes, args.nodes)
    print(f"Scale {delta:.16g}")
    print("Harmonic   radius coefficient")
    for j, value in enumerate(harmonics, 1):
        print(f"{4*j:8d}   {value:.17g}")
    print(f"Refined sampled radii [{radii.min():.12g}, {radii.max():.12g}]")
    print(f"Refined sampled maximum field residual {residual:.4g}")


if __name__ == "__main__":
    main()
