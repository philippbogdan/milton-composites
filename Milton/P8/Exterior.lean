import Milton.P8.Patch

/-! A large region available for the inserts, with any required kernel
already imposed by the surrounding cell. Every dual test uses this cell. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ}

structure Exterior (p : Phase) (R : Submodule ℝ (V d)) (ε : ℝ)
    (c : Cell d) (K : Set (X d)) : Prop where
  openK : IsOpen K
  inside : K ⊆ openPeriod c.lattice
  solid : K ⊆ c.solid
  large : 1 - ε ≤ c.avg.real K
  finite : p = .void → finiteInterface c
  forced : ∀ H y, dual c p H y → H ∈ R
  recovery : ∀ H ∈ R, ∃ y, dual c p H y ∧
    (∀ᵐ x ∂c.avg, x ∈ K → y x = H) ∧
    (∫ x, ‖y x - H‖ ^ 2 ∂c.avg) ≤ ε * ‖H‖ ^ 2

def ExteriorAvailable (p : Phase) (R : Submodule ℝ (V d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c K, Exterior p R ε c K

end Milton.P8
