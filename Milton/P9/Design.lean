import Milton.P9.Block

/-!
# Algebra of the primary and secondary sweeps

Each retained stress S is split across two copies of the primary face
array. On each copy the lower transmitted matrix is upper minus η times
a symmetric perturbation whose column sum vanishes. On summing the two
copies, the difference of the outgoing and incoming force is a multiple
of the spoke vector. All allowed translations are transverse to the
appropriate forces, simultaneously at the primary arrays and the spokes.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic
open scoped InnerProductSpace
variable {d : ℕ}

structure Design (R : Submodule ℝ (V d)) (S : V d) where
  upper : Bool → V d
  delta : Bool → V d
  spoke : Fin d → X d
  weight : Fin d → ℝ
  total : upper false + upper true = S
  normal : ∀ s i, (upper s).val (i,i) ≠ 0
  balanced : ∀ s, (∑ i, column (delta s) i) = 0
  axis : ∀ i, spoke i i = 1
  force : ∀ i, column (delta false) i + column (delta true) i = weight i • spoke i
  motion : ∀ E ∈ Rᗮ, ∀ η : ℝ, 0 < η → ∃ (U : Fin d → X d) (V₀ : X d),
    ∀ i, (U i - V₀) ⬝ᵥ spoke i = 0 ∧ ∀ s,
      U i ⬝ᵥ column (upper s - η • delta s) i = 0 ∧
      (column E i - U i) ⬝ᵥ column (upper s) i = 0

def Generates {κ : Type} [Fintype κ] (R : Submodule ℝ (V d)) (S : κ → V d) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ H ∈ R, ∃ a : κ → ℝ,
    (∀ k, |a k| ≤ B * ‖H‖) ∧ H = ∑ k, a k • S k

end Milton.P9
