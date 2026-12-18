# Checks for paper.tex

From the folder that holds `paper.tex`, run `checks/run.sh` (or `checks/run.sh P5 O.3` for some checks only).
It prints one line per check (identifier, what it checks, PASS or FAIL, details) and exits 1 if any check fails.

Covered: every number, constant, bound, margin, matrix entry and explicit identity printed in the paper, recomputed
exactly (Fractions, sympy) or with rigorous rational or interval bounds; and tests of the lemmas and theorems
(lem:res to lem:rank2, thm:p5 to thm:one, cor:hom) on random laminates in exact arithmetic, on discretised periodic
cells in float64 with stated tolerances, and on the four-rectangle cell from its Fourier series with tail bounds.
Random tests use fixed seeds and report the worst case seen. Section 7 is read from paper.tex and compared with
the paper's definitions and with the Lean statement files.
`TABLE.md` maps each printed value to its check and to the file and function that runs it (code in `py/`).

Requirements: `uv`, and the network on the first run only. The script builds `checks/.venv` (Python 3.12, the pinned
numpy, sympy, mpmath of `requirements.txt`); caches and temporary files stay inside `checks/`. About one minute.
