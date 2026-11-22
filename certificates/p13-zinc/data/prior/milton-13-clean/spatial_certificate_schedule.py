"""Exact sizes and error budget for the finite optimization (S13)."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor


def support_schedule(lower, upper, weight_sum, tolerance):
    """Use common eigenvalue bounds for stiffness and compliance."""
    lower, upper, weight_sum, tolerance = map(
        Fraction, (lower, upper, weight_sum, tolerance)
    )
    if not 0 < lower <= upper or tolerance <= 0 or weight_sum < 0:
        raise ValueError("require 0 < lower <= upper, tolerance > 0, weight_sum >= 0")
    if weight_sum == 0:
        return {"support": "0", "certified_width": "0"}

    dimension = 36
    envelope_hessian = 2 * (dimension - 1) * upper
    smoothing_error = min(lower, tolerance * lower / (10 * upper * weight_sum))
    radius = smoothing_error / (2 * envelope_hessian)

    # Every group ball of radius radius/2 has Haar mass at least 1/cover_size.
    cover_size = (1 + ceil(4 * dimension / radius)) ** (dimension * dimension)
    concentration_loss = 3 * radius**2 / (16 * dimension - radius**2)
    halving_power = ceil(1 / concentration_loss)
    required_halvings = (ceil(2 * cover_size / radius) - 1).bit_length()
    degree = halving_power * required_halvings

    margin = smoothing_error / (1 + 5 * smoothing_error / lower)
    hessian = envelope_hessian + 8 * smoothing_error
    # E_m <= 6/m. Keeping N and K as powers avoids allocating their digits.
    scale_parameter = ceil(6 * hessian / margin)
    log2_bandwidth = 8 * scale_parameter**3 + 4 * scale_parameter + 1
    grid_factor = floor(864 * hessian / margin) + 1
    support_error = 5 * upper * smoothing_error * weight_sum / lower
    return {
        "smoothing_error_b": str(smoothing_error),
        "group_polynomial_degree": degree,
        "jensen_margin_tau": str(margin),
        "gradient_lipschitz_bound_M": str(hessian),
        "scale_parameter_m": scale_parameter,
        "log2_fourier_radius_N": log2_bandwidth,
        "grid_points_per_axis_K": f"{grid_factor} * 2^{4 * log2_bandwidth}",
        "support_width_before_rounding": str(support_error),
    }


def self_test():
    for scale in range(1, 100):
        error = (
            Fraction(1, scale) + Fraction(1, 2 * scale**2)
            + Fraction(3, 2**scale) + Fraction(2, 2 ** (2 * scale))
            + Fraction(26, 2 ** (4 * scale))
        )
        assert error <= Fraction(6, scale)
        assert (error >= Fraction(1, 2)) == (scale <= 3)
    assert 8 * 4**3 + 4 * 4 + 1 == 529

    for lower, upper, weight, tolerance in [
        ("1/2", "2", "1", "1/1000"),
        ("1/11", "7", "17/3", "1/20000"),
        ("1", "1", "1/400", "5"),
    ]:
        result = support_schedule(lower, upper, weight, tolerance)
        margin = Fraction(result["jensen_margin_tau"])
        hessian = Fraction(result["gradient_lipschitz_bound_M"])
        radius = Fraction(result["smoothing_error_b"]) / (140 * Fraction(upper))
        ratio = (1 - radius**2 / 144) / (1 - radius**2 / 576)
        halving_power = ceil(1 / (1 - ratio))
        halvings = result["group_polynomial_degree"] // halving_power
        covering = (1 + ceil(144 / radius)) ** 1296
        assert 2 * covering <= radius * (1 << halvings)
        scale = result["scale_parameter_m"]
        assert 6 * hessian / scale <= margin
        factor = int(result["grid_points_per_axis_K"].split()[0])
        assert 864 * hessian / factor < margin
        assert Fraction(result["support_width_before_rounding"]) <= Fraction(tolerance) / 2
    assert support_schedule(1, 1, 0, 1)["support"] == "0"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "bounds", nargs="*", metavar="number",
        help="common lower bound, common upper bound, sum of weights, tolerance",
    )
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        print("Spatial certificate schedule checks passed.")
    elif len(args.bounds) == 4:
        print(json.dumps(support_schedule(*args.bounds), indent=2))
    else:
        parser.error("give lower upper weight_sum tolerance, or --self-test")
