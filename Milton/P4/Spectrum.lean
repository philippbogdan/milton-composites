import Milton.P4.Matrix
import Milton.P4.Sample
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Eigenframes and local current mixtures

A local mixture fixes the gradient matrix and uses a binary split in
the current matrix. The difference across a split has a left kernel.
-/

noncomputable section
namespace Milton.P4.Patch

open Matrix

def Frame (d : Fin 3 → Vec) : Prop :=
  ∀ i j, d i ⬝ᵥ d j = if i=j then 1 else 0

def spectral (d : Fin 3 → Vec) (g : Vec) : Mat :=
  ∑ i, g i • vecMulVec (d i) (d i)

def Lower (A : Mat) (c : ℝ) : Prop :=
  ∀ v : Vec, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)

def stress (α : ℝ) (A : Mat) : Mat :=
  α • (1:Mat) - (A - 1).adjugate

def stresses (α : ℝ) (g : Vec) : Vec :=
  ![α - (g 1 - 1) * (g 2 - 1),
    α - (g 0 - 1) * (g 2 - 1),
    α - (g 0 - 1) * (g 1 - 1)]

inductive Mixture (A : Mat) : Sample Mat → Prop
  | atom (U : Mat) (hu : U.IsSymm) (hp : (A-U).PosSemidef) (hz : (A-U) * U = 0) :
      Mixture A (.atom U)
  | mix (θ : ℝ) (l r : Sample Mat) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
      (hl : Mixture A l) (hr : Mixture A r)
      (hn : ∃ d : Vec, d ≠ 0 ∧ d ᵥ* (l.E id - r.E id) = 0) :
      Mixture A (.mix θ l r)

end Milton.P4.Patch
