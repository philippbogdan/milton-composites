import Milton.P8.Patch

/-! Exact local conditions on the common porous frame used in Lemma87. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

/-- The inserted material will occupy cubes inside K. Both tests must
be exact there, on the same cell. K may have arbitrary orientation. -/
structure PorousFrame {d : ℕ} (e : V d) (ε : ℝ) (c : Cell d)
    (K : Set (X d)) : Prop where
  regular : c.avg (frontier c.solid) = 0
  openK : IsOpen K
  inside : K ⊆ openPeriod c.lattice
  solid : K ⊆ c.solid
  large : 1 - ε ≤ c.avg.real K
  release : ∃ z : Field d, strain c e z ∧
    (∀ᵐ x ∂c.avg, x ∈ K → z x = 0) ∧
    (∫ x in c.solid, ‖z x‖^2 ∂c.avg) ≤ ε
  recovery : ∀ H : V d, ⟪e,H⟫_ℝ = 0 → ∃ y : Field d, dual c .void H y ∧
    (∀ᵐ x ∂c.avg, x ∈ K → y x = H) ∧
    (∫ x, ‖y x - H‖^2 ∂c.avg) ≤ ε * ‖H‖^2

/-- The part of the frame of Problem 9 and its local stress correction used in the
one-load release, stated for an arbitrary unit symmetric strain. -/
def PorousFrames : Prop :=
  ∀ d : ℕ, dimOK d → ∀ e : V d, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (c : Cell d) (K : Set (X d)), PorousFrame e ε c K

end Milton.P8
