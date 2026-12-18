import Milton.Defs.P8

/-!
Problem 8, rigid contacts. The framework is the closed complement of the
elastic solid. A single open neighborhood serves all allowed loads.
The gradient estimate is on the full displacement correction.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set

def Lemma86 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ R : Submodule ℝ (V d), R ≠ ⊥ → R ≠ ⊤ →
    ∀ ε : ℝ, 0 < ε → ∃ (c : Cell d) (U : Set (X d)),
      volume (c.lattice '' Icc (0 : X d) (fun _ => 1)) = 1 ∧
      IsClosed c.solidᶜ ∧ c.avg (frontier c.solidᶜ) = 0 ∧
      IsOpen U ∧ periodic c.lattice (fun x => x ∈ U) ∧ c.solidᶜ ⊆ U ∧
      c.avg.real U < ε ∧ c.avg (frontier U) = 0 ∧
      (∀ H w G, weakGradient c w G →
        (∀ᵐ x ∂c.avg, x ∉ c.solid → H + sym (G x) = 0) → H ∈ R) ∧
      (∀ H ∈ R, ∃ w G, weakGradient c w G ∧
        (∀ᵐ x ∂c.avg, x ∉ c.solid → H + sym (G x) = 0) ∧
        (∀ x ∉ U, w x = 0) ∧ (∀ᵐ x ∂c.avg, x ∉ U → G x = 0) ∧
        (∫ x, ∑ i, ∑ j, (G x i j)^2 ∂c.avg) ≤ ε^2 * ‖H‖^2)

end Milton.P8
