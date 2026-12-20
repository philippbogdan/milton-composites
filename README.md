# Milton's fourteen problems in the theory of composites: nine answered, two in part, three open

<p align="center"><img src="assets/ball.webp" width="520" alt="A ball made of two nested shells, the outer one copper and the inner one graphite, both pierced by square holes. Square collars stand out all round the ball, the copper ones from the copper shell and the graphite ones through its holes. Two round windows are cut into the shells: inside the inner one, collars stand free on four thin rods each over a pale core."></p>

<p align="center"><b>A solid that gives way to a dilation at almost no cost and keeps almost all of its shear stiffness:<br>the frame of <a href="papers/C/paper.pdf">paper C</a>, Section 4.</b></p>

<sub>A block of solid, drawn as a ball where the paper has a cube, carries rods that end on collars, and the collars are joined into two frames of the same solid, coloured copper and graphite, each one perforated shell whose collars pass through the holes of the other without touching it. The drawing closes shells and collars round the block where in the paper they cover three of its faces, sets the collars far closer together than the construction does and on four rods each where the paper takes many, enlarges all heights across the gap against the widths by one factor, leaves out the next block and the rods that lead from the collars to it, and cuts two round windows into the shells, with the collars left standing, to show the inside.</sub>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/proofs-dark.svg">
  <img src="assets/proofs-light.svg" alt="Fourteen problems in a row: nine marked answered, two answered in part, three open. Under each one a column of dots, the Lean modules that its formal proof imports, all standing on one line labelled propext, Classical.choice, Quot.sound." width="100%">
</picture>

<sub>A filled mark is a problem answered, a half mark one answered in part, a dashed mark one that is open. Under each stand the Lean modules that its formal proof imports, and under all of them the three axioms.</sub>

In 2020 Milton posed [fourteen open problems](https://arxiv.org/abs/2008.03394v1) in the theory of composites. Nine are now answered, two are answered in part, and three are open. [Cao](https://arxiv.org/abs/2610.37899) was first on Problems 1 and 2 and [Chen](https://arxiv.org/abs/2610.11280) on Problem 11, and the [table below](#the-fourteen-problems) says with what. Four of the answers say the same thing: laminates are not enough.

The answers are proved in four papers, A to D, and a fifth, E, says where each of the fourteen problems stands. For every problem one statement is also proved in Lean 4 with Mathlib, and all of these proofs rest on `propext`, `Classical.choice`, `Quot.sound` and no other axiom.

## Read a paper

| | Paper | Problems |
|---|---|---|
| A | [Four rectangles that no laminate reproduces: negative answers to Milton's Problems 5, 2 and 1](papers/A/paper.pdf) | 5, 2, 1 |
| B | [A periodic composite whose conductivity function no laminate approaches](papers/B/paper.pdf) | 4 |
| C | [Zero bulk modulus at almost full shear modulus: the complete G-closure of an elastic solid with voids or rigid inclusions](papers/C/paper.pdf) | 8 to 11, and 14 with a void or rigid phase |
| D | [A stretch of the Bergman-Milton arc attained by laminates, and the doubly coated sphere as one periodic inclusion](papers/D/paper.pdf) | 6, 7 |
| E | [On fourteen problems in the theory of composites](papers/E/paper.pdf) | where each of the fourteen stands, and who was first |

## Recompute the numbers of a paper

```sh
git clone https://github.com/philippbogdan/milton-composites && cd milton-composites
papers/C/checks/run.sh
```

The same for A, B, D and E. A script needs only [uv](https://docs.astral.sh/uv/). It recomputes the numbers and identities of its paper that a reader can recompute and prints one line for each check, and `checks/TABLE.md` beside it maps each printed number to its check. From a fresh clone on macOS 27 (Apple silicon) all five pass, the slowest in about a minute: A 64 checks, B 60, C 93, D 84, E 37.

## Compile the Lean proofs

```sh
git clone https://github.com/philippbogdan/milton-composites && cd milton-composites && ./check.sh
```

[`check.sh`](check.sh) needs git, curl and unzip, and keeps everything it downloads and builds inside the folder, which grows to about 14 GB (Mathlib's archives go where `MATHLIB_CACHE_DIR` points if that is already set). It fetches Lean 4.36.0 and Mathlib with its compiled objects and compiles the 839 files under [`Milton/`](Milton) from source. Then it prints twenty-five statements as Lean holds them, each with the axioms its proof rests on: the fourteen `Milton.Pn.answer : Milton.Pn.Answer`, three further theorems, [`Milton.P8.lemma87`](Milton/P8/Answer.lean), [`Milton.P8.theorem81`](Milton/P8/Theorem81.lean) and [`Milton.P11.concrete`](Milton/P11/Concrete.lean), and the eight theorems of [`Milton/Further`](Milton/Further) that the table below names. Papers A to E describe these statements. Last, Lean's kernel checks every proof again from scratch, with everything in Mathlib that it uses. From a fresh clone on macOS 27 (Apple silicon, `LEAN_NUM_THREADS=4`) it took 15 to 22 minutes, with at most 4.5 GB of memory in one process, and ended:

```
== Statements and axioms
  ...
def Milton.P4.Answer : Prop :=
∃ S s, Milton.P4.specimen S s ∧ s ∉ closure (Milton.P4.reading '' {t | t.Valid})
Milton.P4.answer : Milton.P4.Answer
'Milton.P4.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
  ...

== Kernel replay (leanchecker --fresh Milton): a few minutes, silent until it ends

== 25 of 25 proofs compiled and replayed, each on [propext, Classical.choice, Quot.sound]
```

On the way Lake prints its progress and two linter warnings on style, both in `Milton/P4/SpreadCost.lean`.

## The fourteen problems

| | Where it stands | What is proved in Lean | Paper |
|---|---|---|---|
| 1 | **No.** QW < RW for two positive definite quadratic forms on the gradients of maps from the plane to ℝ<sup>4</sup>. Cao was first, with ℝ<sup>32</sup>. | A strict gap QW < RW at the matrix of paper A, for some pair of positive definite forms and some offset. Without offset, for the explicit pair of forms of the paper, with every sufficiently large M in place of M = 10<sup>20</sup> and a gap above 3 · 10<sup>−31</sup>: `Milton.Homogeneous.homogeneous_gap`. The paper's bound 4.8 · 10<sup>−31</sup> on the gap is in neither. [Statement](Milton/Targets/P1.lean), [proof](Milton/P1/Answer.lean), [without offset](Milton/Further/Homogeneous.lean). | [A](papers/A/paper.pdf) |
| 2 | **No** for n ≥ 2 potentials (at f = 11/25), **yes** for n = 1, as follows from Grabovsky and Nesi. Cao was first, for n ≥ 16. | The no for n = 2, with some M ≥ 1 in place of M = 10<sup>20</sup> and without the paper's bound on the distance to the laminates. Against laminates of every volume fraction, for the second pair of phases of the paper, with every sufficiently large M in place of M ≥ 10<sup>40</sup> and a margin of 3 · 10<sup>−31</sup> in one affine test in place of the distance: `Milton.FreeFraction.free_fraction`. The yes for n = 1 is not formalised. [Statement](Milton/Targets/P2.lean), [proof](Milton/P2/Answer.lean), [every fraction](Milton/Further/FreeFraction.lean). | [A](papers/A/paper.pdf) |
| 3 | **Open.** We have a test equivalent to realisability, which names no constraint. | That equivalence, for every volume fraction. It is not an answer. [Statement](Milton/Targets/P3.lean), [proof](Milton/P3/Answer.lean). | [E](papers/E/paper.pdf) |
| 4 | **No.** One isotropic cubic cell has a conductivity function that no laminate approaches. | A cell whose isotropic conductivity function is not a pointwise limit on (0, ∞) of the functions s<sub>T</sub> of laminates, where s<sub>T</sub> is one third of the trace of the effective tensor of a laminate T, isotropic or not. The cubic symmetry of the paper's cell and its three explicit contrasts are not in it. [Statement](Milton/Targets/P4.lean), [proof](Milton/P4/Answer.lean). | [B](papers/B/paper.pdf) |
| 5 | **No.** The cell of four rectangles has a conductivity law that no laminate approaches. | The same, for the closure of the set of laminate laws. The convex hull is not in it. [Statement](Milton/Targets/P5.lean), [proof](Milton/P5/Answer.lean). | [A](papers/A/paper.pdf) |
| 6 | **Yes.** Laminates of rank at most nine fill an interval of the arc at every volume fraction. | One point of the arc, f = 1/4 and u = 1/2, with periodic cells of volume fraction exactly 1/4 whose effective tensors converge to that of the laminate. The intervals are not in it. [Statement](Milton/Targets/P6.lean), [proof](Milton/P6/Answer.lean). | [D](papers/D/paper.pdf) |
| 7 | **In part.** One connected inclusion per cell. It has infinitely many cavities. | The connected inclusion with its infinitely many cavities, and its effective tensor, in the plane on the square lattice with f = 1/4 and b = 8/17, for pairs of materials that are both positive or both of positive imaginary part. The bound 4 on absorption in the least absorbing direction, for limits of cells on any lattice. Other dimensions, lattices and volumes, and the statement that the cavities reach every point of the boundary and have infinite total surface, are not in it. [Statement](Milton/Targets/P7.lean), [proof](Milton/P7/Assembly.lean). | [D](papers/D/paper.pdf) |
| 8 | **Yes.** One matrix inequality gives the closure at each volume fraction, void or rigid. | The equivalence with the inequality in block form, on every prescribed lattice, and the two ends f = 0 and f = 1. Compactness, convexity, the passage from the block form to the printed inequality and a statement on one cell, which is not the paper's theorem on one cell, are in `Milton.P8.theorem81`. The release of a load is `Milton.P8.lemma87`. [Statement](Milton/Targets/P8.lean), [proof](Milton/P8/Answer.lean). | [C](papers/C/paper.pdf) |
| 9 | **Answered.** Every pair 0 ≤ κ<sub>∗</sub> < κ, 0 < μ<sub>∗</sub> < μ is attained by one isotropic porous cell. | One sequence of isotropic cells with κ<sub>∗</sub> > 0, κ<sub>∗</sub> → 0, μ<sub>∗</sub> → μ and solid fraction tending to 1. One cell for every prescribed pair, κ<sub>∗</sub> = 0 included, is `Milton.ElasticChecks.prescribed_pair`. Its cell is not the one built in the paper. [Statement](Milton/Targets/P9.lean), [proof](Milton/P9/Answer.lean), [prescribed pairs](Milton/Further/ElasticChecks.lean). | [C](papers/C/paper.pdf) |
| 10 | **Answered,** as a corollary of 9: sup(μ<sub>∗</sub> − cκ<sub>∗</sub>) = μ for every c > 0, never attained. | μ<sub>∗</sub> − cκ<sub>∗</sub> < μ for every cell, and convergence to μ along that sequence for every c. The supremum as printed is `Milton.ElasticChecks.penalty`. [Statement](Milton/Targets/P10.lean), [proof](Milton/P10/Answer.lean), [supremum](Milton/Further/ElasticChecks.lean). | [C](papers/C/paper.pdf) |
| 11 | **No.** The supremum is μ. One sheet with κ<sub>∗</sub> = 0 has μ<sub>∗</sub> = 9μ/10. Chen was first past 4μ/5. | One sheet with κ<sub>∗</sub> = 0 and μ<sub>∗</sub> > 4μ/5. The sheet with μ<sub>∗</sub> = 9μ/10 is `Milton.P11.concrete`. The rectangle of moduli at each fraction, one sheet for every pair of the rectangle below its two upper edges, κ<sub>∗</sub> = 0 included, and the supremum μ are `sheet_closure` and `single_sheet` in `Milton.SheetChecks` and `Milton.ElasticChecks.sheet_supremum`. Their sheets are not those built in the paper. [Statement](Milton/Targets/P11.lean), [proof](Milton/P11/Answer.lean), [rectangle and supremum](Milton/Further/ElasticChecks.lean). | [C](papers/C/paper.pdf) |
| 12 | **Open.** We have one sharp bound, for two constructed pairs of materials. | That bound for deformations of finite mean energy, where the deformation that gives equality is not said to be piecewise affine. It is not an answer. [Statement](Milton/Targets/P12.lean), [proof](Milton/P12/Answer.lean). | [E](papers/E/paper.pdf) |
| 13 | **Open.** We have the shear interval only as support numbers of the unknown set. | The description of the set of pairs for polycrystals, with Hill's interval as the range of the bulk modulus and the support numbers as infima over textures periodic on the unit cube and trigonometric trial fields. It is not an answer. [Statement](Milton/Targets/P13.lean), [proof](Milton/P13/Answer.lean). | [E](papers/E/paper.pdf) |
| 14 | **In part.** A void or rigid phase: answered, a rectangle. Two finite phases: open. | The rectangle, with the pure fractions f = 0 and f = 1, and for two finite phases the description of Problem 13, which is not an answer. With voids, one cell for every pair of the rectangle below its two upper edges, either modulus zero included, is `Milton.ElasticChecks.strict_void`. [Statement](Milton/Targets/P14.lean), [proof](Milton/P14/Answer.lean), [one cell](Milton/Further/ElasticChecks.lean). | [C](papers/C/paper.pdf), [E](papers/E/paper.pdf) |

A formal proof certifies the formal statement and nothing else. The statements of the fourteen answers and of the three further theorems are in [`Milton/Targets`](Milton/Targets), and the definitions they use in [`Milton/Defs`](Milton/Defs). The proof of Problem n ends in `Milton/Pn/Answer.lean`, for Problem 7 in `Milton/P7/Assembly.lean`, with the theorem `Milton.Pn.answer : Milton.Pn.Answer`, and on the way it imports modules from other folders of `Milton/`: the proof of Problem 4, for one, runs through `Milton/P6` and `Milton/P3`. `Milton/Common` and `Milton/Companion` hold further modules that the proofs import, and [`Milton/Further`](Milton/Further) holds, among its lemmas, the eight theorems named in the table, which state results of papers A and C closer to the form in which they are printed. They are stated in those files, with definitions from there and from the proof folders. The last section of [paper E](papers/E/paper.pdf) says for each problem how the formal statement differs from the printed one.

Code under the [MIT licence](LICENSE), papers under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Generative AI tools were used to develop and check mathematical arguments, write the Lean proofs and the computational checks, and draft the manuscripts.
