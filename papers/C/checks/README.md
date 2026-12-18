# Checks

One command recomputes every number and identity printed in the paper that a reader could recompute:

```
sh checks/run.sh
```

It needs only [uv](https://docs.astral.sh/uv/), which fetches Python and the pinned numpy, scipy and sympy on first use. It prints one line for each of the 93 checks, PASS or FAIL, then the count, and exits nonzero if any check fails. A FAIL marks a printed statement that does not hold as printed. It takes under a minute. `sh checks/run.sh s3 s8_p11` runs only the checks whose names begin that way.

`TABLE.md` maps each printed number and identity to its check, and lists at its end what is printed and not recomputed.

## What a check does

- Exact numbers are recomputed in exact arithmetic: 2/15, 7/44, 4/3, 23/16, 9/10 against 19/21, 8/9, diag(1/3, 1/4, 1/7), the clearances of the frames, the lengths of the sets K_j.
- A formula is compared with an independent computation, not restated. The fourth-moment formula is compared with projections onto C^{1/2}J_n found by QR. B_f(Π) is reached by iterating the layer formula (3.2) as a minimisation over the jump. The rectangles are recomputed from sphere averages of projections and from the textbook bounds of Hashin and Shtrikman. The link equation (5.2) and the condition e:H = 0 of two links come out of solving every contact of the squares as one linear system. The block of the planar frame is balanced by placing every bundle force at its section. The spatial frame of Section 4.4 is laid out with coordinates for every patch, collar, rod, slab and guard, and the planar framework of Section 5.1 by clipping all its pieces over a period and its neighbours. The formulas for two links are also run with the other orientation of t_2, where they must fail.
- The lemmas "The bound", "Dual tests", "Duality for the incompressible solid" and "Translation" are tested on discrete periodic cells, fields on a grid whose Fourier coefficients lie in J_n or N_n. Their algebra holds exactly there, so the printed statements must hold to rounding. Section 6.4 is tested there too: the responses with a nearly void or nearly rigid phase are found by direct minimisation and compared with B_f(Π) + cδD. A simple laminate is a layered cell.
- Numerical checks use fixed seeds.

The checks do not prove the theorems. The estimates with unnamed constants, the limits and the Lean proofs are not rerun here.

## Files

`run.sh` and `run.py` run the checks. `c1_results.py` to `c8_moduli.py` hold them by section (Section 9 is in `c8_moduli.py`). `common.py` and `discrete.py` hold the shared linear algebra and the discrete cells. `pyproject.toml` and `uv.lock` pin the dependencies.
