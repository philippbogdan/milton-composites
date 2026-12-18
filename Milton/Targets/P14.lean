import Milton.Defs.Bounds
import Milton.Defs.P8

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Set

/-- Every fraction and finite positive contrast, including pure phases,
oppositely ordered moduli, coincidences and both extreme bulks. -/
def Finite : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) →
  ∀ κ₁ μ₁ κ₂ μ₂ f : ℝ, 0 < κ₁ → 0 < μ₁ → 0 < κ₂ → 0 < μ₂ →
    f ∈ Icc (0 : ℝ) 1 →
    sharp (twoPhase d κ₁ μ₁ κ₂ μ₂ f)
      (shifted f κ₁ κ₂ (bulkShift d (min μ₁ μ₂)))
      (shifted f κ₁ κ₂ (bulkShift d (max μ₁ μ₂)))

/-- x,y are the hydrostatic and deviatoric response eigenvalues.
For true void the response is stiffness, for perfect rigidity compliance. -/
def singularPair {d : ℕ} (p : Phase) (D : Tensor d) (f x y : ℝ) : Prop :=
  ∃ U ∈ P8.exactClosure p D f, isotropic U (x / d) (y / 2)

/-- The singular choices mentioned immediately before Milton's question.
A zero compliance eigenvalue allows infinite stiffness in that mode.
The fraction f is always that of the finite solid. Exact pure fractions
are singleton sections. In particular f tending to one does not compute
the exact section at one. -/
def Extreme : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ κ μ : ℝ, 0 < κ → 0 < μ →
    ∃ C S : Tensor d, inverses C S ∧ isotropic C κ μ ∧
    (∀ x y, singularPair .void C 0 x y ↔ x = 0 ∧ y = 0) ∧
    (∀ x y, singularPair .rigid S 0 x y ↔ x = 0 ∧ y = 0) ∧
    (∀ x y, singularPair .void C 1 x y ↔ x = d * κ ∧ y = 2 * μ) ∧
    (∀ x y, singularPair .rigid S 1 x y ↔ x = (d * κ)⁻¹ ∧ y = (2 * μ)⁻¹) ∧
    ∀ f ∈ Ioo (0 : ℝ) 1,
      let b := bulkShift d μ
      let s := shearShift d κ μ
      (∀ x y, singularPair .void C f x y ↔
        x ∈ Icc 0 (d * f * κ * b / (b + (1 - f) * κ)) ∧
        y ∈ Icc 0 (2 * f * μ * s / (s + (1 - f) * μ))) ∧
      (∀ x y, singularPair .rigid S f x y ↔
        x ∈ Icc 0 (f / (d * (κ + (1 - f) * b))) ∧
        y ∈ Icc 0 (f / (2 * (μ + (1 - f) * s))))

def Answer : Prop := Finite ∧ Extreme

end Milton.P14
