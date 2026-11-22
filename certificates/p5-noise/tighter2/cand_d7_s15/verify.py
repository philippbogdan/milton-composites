"""Verify the uniform two-sided conductivity error of the integer-specified tree.

From the project root: xpu env OPENBLAS_NUM_THREADS=2 python experiment/verify.py
"""
import argparse
import csv
import json
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from bound_poly_exact import Q, certify as certify_page, quantized_input
from coefficients import C, RHO, compute, dual_coeff, pack
from fe_cert_exact import certify_exact
from roundoff import check_recorded
from tree_cert import certify as certify_tree


HERE = Path(__file__).resolve().parent
import os
DEGREE = int(os.environ.get("VERIFY_DEGREE", "17"))   # modified in this copy: degree selectable


def check_cell(path):
    with np.load(path) as archive:
        return certify_exact(archive)


def check_tree(path):
    with (HERE / "tree.csv").open(newline="") as file:
        rows = list(csv.reader(file))
    params = np.array(rows[1:], dtype=np.int64)
    with np.load(path) as archive:
        fractions = archive["frac"]
        checks = (np.array_equal(params[:, 0], np.arange(len(fractions))),
                  np.array_equal(params[:, 1], fractions),
                  np.array_equal(params[:, 2:], archive["normal"]))
        if not all(checks):
            raise ValueError("tree.csv differs from the archived laminate")
        details = certify_tree(archive)
        mass = [Fraction(int(f), 10**10) for f in fractions]
        mass.extend(Fraction(int(i % 2 == 0)) for i in range(len(fractions)+1))
        for i in reversed(range(len(fractions))):
            f = mass[i]
            mass[i] = f*mass[2*i+1] + (1-f)*mass[2*i+2]
        details["phase_one_fraction"] = str(mass[0])
    relative = 10.00001 * details["coefficient_radius"]
    details["effective_error"] = 1.000001 * relative/(1-relative)
    return details


def polynomial(model, out, inverse, metrics):
    with np.load(model) as archive:
        data = compute(archive["coeff"], DEGREE, inv=inverse)
    full = data.pop("full")
    if inverse:
        full = dual_coeff(data["exp"], full)
    np.savez(out, coeff=C*pack(full), **data)
    return check_recorded(model, out,
                          gram_error=metrics["coefficient_radius"],
                          ref_floor=metrics["reference_lower"])


def signed_gap(first, second, angular):
    with np.load(first) as a, np.load(second) as b:
        exp = a["exp"].astype(np.int64)
        if not np.array_equal(exp, b["exp"]):
            raise ValueError("incompatible polynomial exponents")
        left, right = a["coeff"], b["coeff"]
        gap = left - right
        # Every spin monomial has modulus <= 1. Allow for both components
        # of complex subtraction, packed off-diagonals and the positive sum.
        magnitude = sum(float((abs(m.real)+abs(m.imag)).sum()) for m in (left,right))
        subtract_error = max(1.,magnitude) * 16*2.**-53
    integers, radial_error = quantized_input(exp, gap)
    pages = [certify_page(exp, integers, radial_error, page, DEGREE, angular, 16)
             for page in range(4)]
    return {"pages": pages, "polynomial_upper": max(p["numerator"] for p in pages)/Q,
            "subtraction_error": subtract_error}


def verify(work, angular):
    cell_file = HERE.parent / "cell_certified.npz"
    tree_file = HERE / "tree_final_model.npz"
    cell = check_cell(cell_file)
    tree = check_tree(tree_file)
    print("Sum of checkerboard and tree matrix radii",
          cell["coefficient_radius"], tree["coefficient_radius"], flush=True)
    upper_name, lower_name, tree_name = [Path(work)/(tag+".npz") for tag in ("upper","lower","tree")]
    upper_budget = polynomial(cell_file, upper_name, False, cell)
    lower_budget = polynomial(cell_file, lower_name, True, cell)
    tree_budget = polynomial(tree_file, tree_name, False, tree)
    upper = signed_gap(upper_name, tree_name, angular)
    lower = signed_gap(tree_name, lower_name, angular)
    for gap, budget in ((upper, upper_budget), (lower, lower_budget)):
        gap["upper_bound"] = float(np.nextafter(
            gap["polynomial_upper"] + gap["subtraction_error"] + budget["physical_total"]
            + tree_budget["physical_total"] + cell["effective_error"] + tree["effective_error"]
            + 1.e-14, np.inf))
    separation = max(upper["upper_bound"], lower["upper_bound"])
    fraction = Fraction(tree["phase_one_fraction"])
    # Modified in this copy: allow a tree fraction on either side of 11/25.  Above it, dilute with pure
    # phase 2 in proportion q = 1-(11/25)/f; below it, with pure phase 1 in proportion q = (11/25-f)/(1-f).
    # Either way the added phase lies between T/10 and 10T, so the response moves by at most 9q.
    target = Fraction(11,25)
    fraction_correction = 1-target/fraction if fraction >= target else (target-fraction)/(1-fraction)
    assert 0 <= fraction_correction < Fraction(1,100)
    equal_fraction_bound = float(np.nextafter(separation + 9*float(fraction_correction) + 1.e-14, np.inf))
    result = {"degree": DEGREE, "radius": RHO, "reference_conductivity": C,
              "angular_grid": angular, "cell_model": cell, "tree_model": tree,
              "upper_error_budget": upper_budget, "lower_error_budget": lower_budget,
              "tree_error_budget": tree_budget, "upper_gap": upper, "lower_gap": lower,
              "uniform_upper_bound": separation, "matched_fraction_upper_bound": equal_fraction_bound}
    print("Uniform operator-norm upper bound", separation, flush=True)
    print("With fraction fixed to 11/25", equal_fraction_bound, flush=True)
    if separation >= .002:
        raise RuntimeError("the requested two-sided error threshold did not pass")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--angular", type=int, choices=(64,128,256), default=128)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(dir=HERE, prefix="verify-") as scratch:
        result = verify(scratch, args.angular)
    if args.out:
        args.out.write_text(json.dumps(result, indent=2)+"\n")
