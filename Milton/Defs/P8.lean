import Milton.Defs.Elastic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Ring

/-!
Problem 8. We distinguish the exact-fraction closure over all lattices,
the exact-fraction closure over a prescribed lattice, and the joint closure
of fraction and response with null phase boundaries.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

def dimOK (d : ℕ) : Prop := d = 2 ∨ d = 3

def material (p : Phase) (C : Tensor d) : Tensor d :=
  match p with
  | .void => C
  | .rigid => C.inverse

def cellTensors (p : Phase) (D : Tensor d) (f : ℝ) : Set (Tensor d) :=
  {T | ∃ c : Cell d, c.frac = f ∧ response c p D T}

def exactClosure (p : Phase) (D : Tensor d) (f : ℝ) : Set (Tensor d) :=
  closure (cellTensors p D f)

def fixedClosure (p : Phase) (D : Tensor d) (f : ℝ) (L : Lattice d) : Set (Tensor d) :=
  closure {T | ∃ c : Cell d, c.lattice = L ∧ c.frac = f ∧ response c p D T}

def regularPairs (p : Phase) (D : Tensor d) : Set (ℝ × Tensor d) :=
  {u | ∃ c : Cell d, c.avg (frontier c.solid) = 0 ∧
    c.frac = u.1 ∧ response c p D u.2}

/-- The set 𝒫_f. The approximating fractions may vary, as may
the lattices. This is a section of a closure in the product topology. -/
def joint (p : Phase) (D : Tensor d) (f : ℝ) : Set (Tensor d) :=
  {A | (f, A) ∈ closure (regularPairs p D)}

def unitNormal (n : X d) : Prop := ∑ i, (n i) ^ 2 = 1

def strainJump (n : X d) : Submodule ℝ (V d) where
  carrier := {F | ∃ a : X d, ∀ i j, F.val (i,j) = (a i * n j + n i * a j) / 2}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro i j
    change (0 : ℝ) = (0 * n j + n i * 0) / 2
    ring
  add_mem' := by
    rintro F H ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, ?_⟩
    intro i j
    change F.val (i,j) + H.val (i,j) = ((a i + b i) * n j + n i * (a j + b j)) / 2
    rw [ha i j, hb i j]
    ring
  smul_mem' := by
    rintro r F ⟨a, ha⟩
    refine ⟨r • a, ?_⟩
    intro i j
    change r * F.val (i,j) = (r * a i * n j + n i * (r * a j)) / 2
    rw [ha i j]
    ring

/-- Admissible field jumps. For a stress, J_n orthogonal is equivalently Hn=0. -/
def jump (p : Phase) (n : X d) : Submodule ℝ (V d) :=
  match p with
  | .void => strainJump n
  | .rigid => (strainJump n)ᗮ

/-- Explicit graph of the positive square root. -/
def root (D R : Tensor d) : Prop := pd R ∧ ∀ F, R (R F) = D F

def direction (p : Phase) (R : Tensor d) (n : X d) : Tensor d :=
  (((jump p n).map R.toLinearMap)ᗮ).starProjection

/-- One finite convex combination, common to every load. -/
def moments (p : Phase) (R : Tensor d) : Set (Tensor d) :=
  convexHull ℝ (direction p R '' {n | unitNormal n})

def ratio (f : ℝ) : ℝ := (1 - f) / f

def upper (R : Tensor d) (f : ℝ) (M : Tensor d) : Tensor d :=
  let I := ContinuousLinearMap.id ℝ (V d)
  let q := ratio f
  R.comp ((I - q • (M + q • I).inverse).comp R)

/-- The block inequality, written as its quadratic form on V × V.
R is the positive square root of the solid law D. -/
def block (R : Tensor d) (f : ℝ) (M T : Tensor d) : Prop :=
  ∀ Z Y, 0 ≤ ⟪Z, Z⟫_ℝ - quad T (R.inverse Z) +
    2 * Real.sqrt (1-f) * ⟪Z, Y⟫_ℝ + (1-f) * ⟪Y, Y⟫_ℝ + f * quad M Y

def oldTest (p : Phase) (D : Tensor d) (f : ℝ) (T : Tensor d) : Prop :=
  selfAdj T ∧ ∃ R M, root D R ∧ M ∈ moments p R ∧ block R f M T

def test (p : Phase) (D : Tensor d) (f : ℝ) (T : Tensor d) : Prop :=
  psd T ∧ ∃ R M, root D R ∧ M ∈ moments p R ∧ block R f M T

def bound (p : Phase) (D : Tensor d) (f : ℝ) (T : Tensor d) : Prop :=
  psd T ∧ ∃ R M, root D R ∧ M ∈ moments p R ∧ psd (upper R f M - T)

def strictBound (p : Phase) (D : Tensor d) (f : ℝ) (T : Tensor d) : Prop :=
  psd T ∧ ∃ R M, root D R ∧ M ∈ moments p R ∧ pd (upper R f M - T)

/-- Sequential ideal layers beginning with pure extreme phase. At each step
the new child is pure elastic material. The previous response has share t. -/
inductive Layers (p : Phase) (D : Tensor d) : ℝ → Tensor d → Prop
  | start : Layers p D 0 0
  | step {g : ℝ} {A U : Tensor d} {t : ℝ} {n : X d} :
      Layers p D g A → 0 < t → t < 1 → unitNormal n → selfAdj U →
      (∀ F, IsLeast {r | ∃ j ∈ jump p n, r =
          t * quad A (F + (1-t) • j) + (1-t) * quad D (F - t • j)} (quad U F)) →
      Layers p D (t*g+(1-t)) U

/-- Finite (d−1)-dimensional boundary measure in a compact period.
Euclidean and maximum norms give equivalent finiteness tests. -/
def finiteInterface (c : Cell d) : Prop :=
  IsClosed c.solid ∧
    Measure.hausdorffMeasure ((d : ℝ) - 1)
      (frontier c.solid ∩ c.lattice '' Icc (0 : X d) (fun _ => 1)) < ⊤

/-- Short out one mode. Lemma87 applies this formula only to A positive
definite and e a unit vector. -/
def short (A : Tensor d) (e : V d) : Tensor d :=
  A - (1 / quad A e) • InnerProductSpace.rankOne ℝ (A e) (A e)

end Milton.P8
