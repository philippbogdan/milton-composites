# Every printed number and its check

One command, from the folder that holds `paper.tex`:

```sh
checks/run.sh
```

It needs only `uv`, runs `checks/check.py` (exact arithmetic in sympy), prints one line per check and exits 1 if any check fails. A check also fails if the number it guards no longer stands in `paper.tex`, so this table cannot go stale unnoticed. 37 checks, all passing on 18 December 2026.

| Where in the paper | What is printed | Check |
|---|---|---|
| Conventions | the four-rectangle cell has volume fraction 11/25 | `cell-area` |
| Problem 1 | the displayed wells W_0, W_1 are the pair of Problem 2 on two columns and its dual on the other two | `p1-wells` |
| Problem 1 | the gap exceeds 4.8e-31 at M = 1e20, t = 1e-8 | `p1-gap` (arithmetic on the two margins proved in [A]) |
| Problem 2 | every laminate stays at distance at least 5e-31 | `p2-distance` (arithmetic on the two margins proved in [A]) |
| Problem 2 | the same distance for the second pair, with M at least 1e40, against laminates of every volume fraction | `p2-free` (arithmetic on the margins of Theorem 5' of [A]) |
| Problem 2 | the margins 5.5e-7 for laminates and 4.1e-8 for the cell | `p2-margins` (arithmetic on the estimates 1/(225*7500) - 4t and 18750/(7500 sqrt(M)) + 4t proved in [A]) |
| Problem 3 | the two coated-sphere laws at f = 1/2 | `p3-coated` |
| Problem 3 | their mean satisfies Milton's (3.9) and (3.11) | `p3-conditions-39-311` |
| Problem 3 | their mean satisfies (3.8) | `p3-condition-38` |
| Problem 3 | their mean satisfies (3.12) | `p3-condition-312` |
| Problem 3 | the value 8(1+i)/13 at sigma = i, inside the disk of centre -(1+i)/2 and radius sqrt(5/2) | `p3-midpoint` |
| Problem 3 | that disk is the one the bound of Kern, Miller and Milton excludes: coated and doubly coated spheres lie on its boundary, the single-pole arc lies outside | `p3-circle`, `p3-doubly-coated`, `p3-side` |
| Problem 4 | the 48 symmetries of the cube | `p4-symmetries` |
| Problem 5 | Y is 9 or -6, Z is -1 or 4, and Y+3Z-6 = 0 on the cell, Y-3Z+3 = 0 off it | `p5-relations` |
| Problem 5 | the mean is at least 1/225 for every laminate | `p5-residual` (the constant 10/2213 of the tree lemma of [A]) |
| Problem 5 | the weights p(n) and r(n) at imaginary shear, with p + r at most 1 | `p5-weights` |
| Problem 6 | the single-pole arc and its ends (1-f)/3 and 1-f/3 | `p6-arc-ends` |
| Problem 6 | for every f and u the laminate A, B, C, D, E, F has volume fraction f and effective tensor K_f(u,z) I | `p6-stretch` (symbolic in f, u, z) |
| Problem 6 | its six proportions lie in (0,1) on the stretch, and the stretch at f = 1/4 is 7/16 < u < 7/12 | `p6-shares` |
| Problem 6 | the second stretch, by exchanging the materials | `p6-mirror` |
| Problem 6 | K_{1/4}(1/2, z) = (z^2+10z+5)/(8(z+1)) | `p6-laminate` |
| Problem 6 | the eight earlier values of u, seven of them at f = 1/4 | `p6-known` |
| Problem 6 | r_0(f), its value (83 - sqrt 481)/144, about 0.42409, at f = 1/4, and the thresholds (5 +- sqrt 5)/10 | `p6-interval` (the formula and the numbers. The laminate of rank at most nine is in [D] and is recomputed by its checks, not here) |
| Problem 6 | Im eps = 1 + 1/(8[(1-u)^2+u^2]), eps = 1/2 + 5i/4 at u = 1/2, 81/65 at u = 7/16, 0.3% less | `p6-absorption` |
| Problem 7 | the formula C_n, and rho = 15/32 at f = 1/4, b = 8/17; the tensor 4i I at p = -15+i, q = 1+i; each material alone absorbs at rate 1 | `p7-coat`, `p7-disk` |
| Problem 7 | the bound 4 on the mean absorption | `p7-bound` (the top of the disc proved in [D]) |
| Problem 8 | 5 fourth moments in the plane and 15 in space | `p8-moments` |
| Problem 11 | the rectangle kappa* <= f mu/(1-f), mu* <= f mu/(2-f), from the rectangle of Problem 14 for kappa' = mu' = 2 mu | `p11-rectangle` |
| Problem 11 | f/(2-f) passes 4/5 at f = 8/9 and 0.8528 at f = 0.9206; 9/10 is below its value 19/21 at f = 19/20 | `p11-numbers` |
| Problem 12 | the lower bound and the energy of the layered deformation both equal B_g | `p12-algebra` |
| Problem 12 | h(1/4) = 1/2, minimal energies 9/14 and 2/3 at J = 1/4, gamma = 1, and 2 gamma^2/5 at J = 1 | `p12-numbers` |
| Problem 12 | h convex, g concave, |Q(F)|^2 = |F|^2 - 2 det F | `p12-convexity` |
| Problem 14 | the ends of the rectangles are the bounds of Hashin and Shtrikman with a void or rigid second phase, d = 2, 3 | `p14-hs` |
| Problem 14 | kappa_max = 2/15 and mu_max = 7/44 at kappa = 1/3, mu = 1/2, f = 1/2, d = 3 | `p14-example` |

Numbers that are quoted and not recomputed here:

- Cao's 16 potentials and 2 x 32 matrices (arXiv:2610.37899) and Chen's 0.8528 (arXiv:2610.11280).
- The eight earlier values of u as values of the geometries of Milton (1981) and of Kern, Miller and Milton (arXiv:2006.03830). The check confirms only the formulas, that the values lie on the arc and that they differ from 1/2.
- The estimates behind the margins 5.5e-7 and 4.1e-8 (Problem 2), the margin 6.1e-8 (Problem 1), the constant 10/2213 behind 1/225, and the disc of centre 7i/3 and radius 5/3 behind the bound 4 are proved in the companion papers [A] and [D]. Their own check scripts recompute them. Here only the last step of arithmetic is checked.
- The value 1.24648 of a laminate of two of the earlier geometries (Problem 6) is computed in [D].
- The ranges f <= 2/3 and f >= 1/3 of the third and the sixth earlier point (Problem 6) are those of Kern, Miller and Milton, as tabulated in [D].
- The contrasts 1 + 1/b and 1 + 2/b (Problem 4) are those of [B], and "rank at most nine" (Problem 6) is the count of stages in [D]. "Rank six" is the six displayed layerings of Theorem 6.
- "The least at which the closures over all volume fractions differ" (Problem 2) is Theorem 2(b) at every fraction with the sentence of Theorem 2(a) on the second pair, which is Theorem 5' of [A].
- The counts on page 1 (nine answered, two in part, three open) are the fourteen status lines of the table.
