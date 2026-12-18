import Milton.Targets.P14

/-!
The rectangles of Problem 14 for a void or rigid phase. Finite response eigenvalues include zero in
either coordinate. For rigidity these are compliances.
-/

noncomputable section
namespace Milton.Companion.P14
open Milton.Elastic Milton.Bounds Milton.P8 Set

def maxHydro (d : ℕ) (κ μ f : ℝ) : Phase → ℝ
  | .void => d*f*κ*bulkShift d μ / (bulkShift d μ + (1-f)*κ)
  | .rigid => f / (d*(κ + (1-f)*bulkShift d μ))

def maxShear (d : ℕ) (κ μ f : ℝ) : Phase → ℝ
  | .void => 2*f*μ*shearShift d κ μ / (shearShift d κ μ + (1-f)*μ)
  | .rigid => f / (2*(μ + (1-f)*shearShift d κ μ))

/-- The complete closed rectangles and the single-cell assertion in
the strict range, even on the zero and infinite axes. -/
def Rectangle : Prop :=
  Milton.P14.Extreme ∧
  ∀ d : ℕ, (d = 2 ∨ d = 3) →
  ∀ κ μ : ℝ, 0 < κ → 0 < μ →
  ∀ C : Tensor d, isotropic C κ μ → ∀ p : Phase, ∀ f ∈ Ioo (0:ℝ) 1,
  ∀ x ∈ Ico (0:ℝ) (maxHydro d κ μ f p),
  ∀ y ∈ Ico (0:ℝ) (maxShear d κ μ f p),
    ∃ c : Cell d, c.frac = f ∧ ∃ T, response c p (material p C) T ∧
      isotropic T (x/d) (y/2)

end Milton.Companion.P14
