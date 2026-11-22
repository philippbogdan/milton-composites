"""Exact factored sizes for the uniform outer set in SOLUTION.md, equations (5)-(8)."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor


def schedule(fraction, contrasts, gap):
    f = Fraction(fraction)
    z = tuple(map(Fraction, contrasts))
    gap = Fraction(gap)
    if not 0 <= f <= 1 or not z or min(z) <= 0 or gap <= 0:
        raise ValueError("Require a fraction in [0,1], positive contrasts and a positive gap.")
    if f in (0, 1):
        return {"exact_pure_phase_readings": [str(zi if f else 1) for zi in z]}

    lam = min(Fraction(1), *z)
    cap = max(Fraction(1), *z)
    c = min(Fraction(1, 3), lam, 1 / cap)
    upper = max(Fraction(3), cap, 1 / lam)
    recovery = cap + 2 * cap**2 / (lam * min(f, 1 - f))
    eta = (gap / (4 * recovery))**2
    norm_bound = 3 * len(z) * (1 + cap**2) + 1 + f**2
    beta = min(c, eta * c / (5 * upper * norm_bound))

    dimension = 18 * len(z) + 2
    envelope_bound = 2 * (dimension - 1) * upper
    radius = beta / (2 * envelope_bound)
    cover_size = (1 + ceil(4 * dimension / radius))**(dimension**2)
    xi = (1 - radius**2 / (4 * dimension)) / (1 - radius**2 / (16 * dimension))
    # xi^halving_power <= 1/2, since (1-v)^k <= 1/(1+kv).
    halving_power = ceil(1 / (1 - xi))
    halvings = (ceil(2 * cover_size / radius) - 1).bit_length()
    degree = halving_power * halvings
    margin = beta / (1 + 5 * beta / c)
    hessian = envelope_bound + 8 * beta
    m = ceil(6 * hessian / margin)
    log2_n = 8 * m**3 + 4 * m + 1
    grid_factor = 1 + floor(864 * hessian / margin)

    assert halving_power * (1 - xi) >= 1
    assert 2 * cover_size <= radius * (1 << halvings)
    assert 6 * hessian / m <= margin
    assert 864 * hessian / grid_factor < margin
    assert (5 * upper / c) * beta * norm_bound <= eta
    assert recovery**2 * eta <= (gap / 4)**2
    return {
        "field_dimension": dimension,
        "coercivity_c": str(c),
        "upper_eigenvalue_H": str(upper),
        "recovery_constant_C": str(recovery),
        "excess_budget_eta": str(eta),
        "minorant_parameter_beta": str(beta),
        "polynomial_degree": degree,
        "jensen_margin_tau": str(margin),
        "hessian_bound_M": str(hessian),
        "shell_parameter_m": m,
        "log2_fourier_radius_N": log2_n,
        "grid_K_as_factor_times_N_to_the_fourth": grid_factor,
        "outer_set_distance_budget": str(gap / 4),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fraction", required=True)
    parser.add_argument("--gap", required=True)
    parser.add_argument("contrasts", nargs="+")
    args = parser.parse_args()
    try:
        parameters = schedule(args.fraction, args.contrasts, args.gap)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(parameters, indent=2))


if __name__ == "__main__":
    main()
