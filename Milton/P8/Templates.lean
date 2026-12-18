import Milton.P8.Rim
import Milton.P8.RimAssembly

/-! The simultaneous physical rim construction, with the unrestricted
dimension version used by the porous-cell result. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

theorem localTests_all :
  ∀ d : ℕ, 2 ≤ d → ∀ (p : Phase) (D : Tensor d), pd D →
  ∀ c : Cell d, c.avg (frontier c.solid) = 0 →
  ∀ (n m : ℕ) (F : Fin n → V d) (z : Fin n → Field d)
    (H : Fin m → V d) (y : Fin m → Field d),
    (∀ i, primal c p (F i) (z i)) → (∀ j, dual c p (H j) (y j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ U : Set (X d), U ⊆ openCube d ∧ NullMeasurableSet U volume ∧
      volume (frontier U) = 0 ∧ |cubeFrac U - c.frac| ≤ ε ∧
      (∀ i, ∃ z' : Field d, localTest p (F i) z' ∧
        cubeCost U D z' ≤ energy c D (z i) + ε) ∧
      ∀ j, ∃ y' : Field d, localTest p.other (H j) y' ∧
        (∀ᵐ x ∂volume, x ∈ U → y' x = 0) ∧
        cubeCost U D.inverse y' ≤ energy c D.inverse (y j) + ε :=
  localTests_all_of_smooth smoothTests

theorem localTests : LocalTests := localTests_of_smooth smoothTests

end Milton.P8
