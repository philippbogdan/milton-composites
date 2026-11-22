# Verification commands

Run from the repository root unless a command says otherwise. The computations establish the finite parts specified in the article. The proofs also use analytic arguments in the article and supplement.

| Problem | Entry point and scope |
| --- | --- |
| 1 and 2 | The field-count threshold is proved in Supplement S1. The scripts under `certificates/p2-threshold/verify` give finite cell and laminate checks. |
| 3 | `python certificates/p3-joint/certificate.py` checks the rational witness, the two-reading fits, and the sharp three-reading discrepancy. |
| 4 | `python proofs/p4/verify_reciprocal_endpoint_tests.py` and `python proofs/p4/verify_oblique_ratio25.py` check the endpoint separator and the 42-split laminate. See also `python certificates/baseline/p04.py`. |
| 5 | `python certificates/p5-noise/verify_band_identities.py` checks the area and polynomial identities. The uniform enclosure commands are below. |
| 6 | In `proofs/p6`, run `verify_band.py`, `verify_recursion.py`, and `verify_reflected.py` for layer identities. The `follow-up` directory contains the upper join and direct, propagated, and radial-shell checks cited in the supplement. Run `python certificates/p6-late/verify_tree.py` at the repository root for the additional rational tree. |
| 7 | The square-lattice and triangular-lattice commands are below. `python certificates/baseline/p07/optical.py` checks the exact optical substitution, and `certificates/baseline/p07/certify_star_solid.py` checks the quarter-fraction enclosure. |
| 8, 9, and 10 | The tensor characterization and the zero-bulk, full-shear construction are analytical. |
| 11 | `python certificates/p11-stroke/verify.py` checks the finite-stroke formulas. `python certificates/p11-zero/checks/check_cut_vertices.py 14 200000` runs the exact cut-line check. The other scripts in that directory check geometry and field identities. |
| 12 | `python certificates/p12-rubber/verify.py` checks the explicit rubber example and the stated shear optimum. |
| 13 | `python certificates/p13-zinc/replay.py certificates/p13-zinc/certificates/zinc66_growth.json` checks both brackets, and `python proofs/p13-shapes/moment_gap.py` checks the rational counterexample to the quadratic test. |
| 14 | The section, coating, and cubic exclusions are under `proofs/p14`. The C15 commands are below. |

## Baseline and Problem 5

```sh
python certificates/baseline/replay.py
VERIFY_DEGREE=17 OPENBLAS_NUM_THREADS=1 python certificates/p5-noise/tighter2/cand_d7_s135w3/verify.py --angular 256 --out fitted.json
VERIFY_DEGREE=17 OPENBLAS_NUM_THREADS=1 python certificates/p5-noise/tighter2/cand_d7_s15/verify.py --angular 256 --out fraction.json
```

The baseline planar grid check builds a C++17 program with Boost.Multiprecision. In the Problem 5 program, the CPU path is available by default. CuPy is optional for the GPU path.

## Problem 7

```sh
python certificates/p7-intervals/verify_bindings.py
python certificates/p7-intervals/verify_provenance.py
python certificates/p7-intervals/replay_intervals.py --fresh sample --jobs 2 --out square-replay
python certificates/p7-intervals/replay_extensions.py --fresh sample --jobs 2 --out square-extension
python certificates/p7-second/sbcert.py --out triangular.json
python certificates/p7-second/optical_branches.py
python certificates/p7-second/check_independent.py
```

Use `--fresh all` for a full rerun of either square-lattice driver. The standard data contains 22,576 original records and the extension contains 66,304. The provenance input includes the digests and indexing evidence used by the verifier. The archived execution account details are omitted.

For the simple-cubic cavity-count checks, run the following from `certificates/p7-cavities` with a C compiler available.

```sh
python certify_physical_obstacle.py
python certify_rotation_upper.py
python certify_real_ray_extension.py
python certify_exterior_cavity_caps.py
python certify_dual_cover.py
```

The two exploratory scripts named `proto/proto2.py` and `proto/proto4.py` in the triangular-lattice supplement are absent from the archive. They concern floating-point design diagnostics. The proof-level enclosures and independent check are provided above. The supplement's `sblattice.py` is at `certificates/p7-second/sblattice.py`.

## Problem 14 and the C15 witness

```sh
python proofs/p14/verify_c15_projection.py
python proofs/p14/verify_c15_seeds.py
python proofs/p14/c15_streamed.py verify certificates/p14-C15/half-volume-mesh80.npz
python proofs/p14/verify_translation_contrast_branch.py
```

The seed check requires a C++17 compiler and Boost.Multiprecision. The streamed verifier gives the outward interval [0.7001559314, 0.7007313920] for the supplied texture. The universal upper bound of 119/144 is derived separately.

Run the other coating and section checks from `proofs/p14`, including `verify_planar_circular_assemblages.py`, `verify_spatial_spherical_assemblages.py`, `verify_spatial_cubic_exclusion.py`, `verify_spatial_cubic_margin.py`, `verify_fiftyfold_tree.py`, and `verify_coating_angular_bounds.py`.
