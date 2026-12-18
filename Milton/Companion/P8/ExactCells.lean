import Milton.Companion.P8.Insertion

/-! Problem 8, exact cells. The positive definite case
prescribes a full lattice before the cell is chosen. Its extreme phase
then consists of separated closed cubes in the interior of a period.
The all-rank assertion permits a suitable lattice and measurable phases.
The finite-interface requirement for a closed solid representative
is separately recorded in Theorem81. -/

namespace Milton.P8
open Milton.Elastic

def Theorem89 : Prop :=
  ∀ d : ℕ, dimOK d → ∀ C : Tensor d, pd C → ∀ p : Phase,
    let D := material p C
    ∀ f : ℝ, 0 < f → f < 1 → ∀ T, strictBound p D f T →
      (∃ c : Cell d, c.frac = f ∧ response c p D T) ∧
      (pd T → ∀ L : Lattice d, ∃ c : Cell d, c.lattice = L ∧
        insertGeometry c ∧ c.frac = f ∧ response c p D T)

end Milton.P8
