import Milton.Defs.Elastic

/-!
Problem 8, duality for the cell problem. A normalized cell average is used throughout. The
constitutive tensor need only be measurable and uniformly positive and
bounded on the solid. Values off the solid are unrestricted.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ}

/-- A uniformly elliptic self-adjoint constitutive field on the solid. -/
def solidLaw (c : Cell d) (D : X d → Tensor d) : Prop :=
  AEStronglyMeasurable D (c.avg.restrict c.solid) ∧
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᵐ x ∂(c.avg.restrict c.solid), selfAdj (D x) ∧
      ∀ F, a * ‖F‖^2 ≤ quad (D x) F ∧ quad (D x) F ≤ b * ‖F‖^2

def solidEnergy (c : Cell d) (D : X d → Tensor d) (z : Field d) : ℝ :=
  ∫ x in c.solid, quad (D x) (z x) ∂c.avg

def solidResponse (c : Cell d) (p : Phase) (D : X d → Tensor d) (A : Tensor d) : Prop :=
  selfAdj A ∧ ∀ F,
    IsGLB {r | ∃ z, primal c p F z ∧ r = solidEnergy c D z} (quad A F)

/-- The inverse on the range, extended by zero on the kernel. -/
def partialInverse (A J : Tensor d) : Prop :=
  psd J ∧ (∀ H ∈ LinearMap.range A.toLinearMap, A (J H) = H ∧
      J H ∈ LinearMap.range A.toLinearMap) ∧ (∀ H, A H = 0 → J H = 0)

/-- Duality for the cell problem, including the variable-law version, the dual
inequality, attainment and the infinite cost outside the range. The
last case means that there exists no supported dual with that mean. -/
def Lemma82 : Prop :=
  ∀ d : ℕ, ∀ (c : Cell d) (p : Phase) (D : X d → Tensor d), solidLaw c D →
    (∃! A, solidResponse c p D A) ∧
    ∀ A, solidResponse c p D A →
      let B := fun x => (D x).inverse
      psd A ∧
      (∀ F H y, dual c p H y → 2 * ⟪F,H⟫_ℝ - solidEnergy c B y ≤ quad A F) ∧
      (∀ F, ∃ y, dual c p (A F) y ∧ solidEnergy c B y = quad A F) ∧
      ∃ J, partialInverse A J ∧
        (∀ H ∈ LinearMap.range A.toLinearMap,
          IsLeast {r | ∃ y, dual c p H y ∧ r = solidEnergy c B y} (quad J H)) ∧
        (∀ H ∉ LinearMap.range A.toLinearMap, ¬ ∃ y, dual c p H y)

end Milton.P8
