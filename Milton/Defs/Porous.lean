import Milton.Defs.Elastic

/-!
Problems 9 to 11. The solid modulus pair is (κ, μ), the effective pair
is (K, M). The cell includes the whole period, including the voids.
-/
noncomputable section
namespace Milton.Porous

open Milton.Elastic MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {d : ℕ}

/-- Each individual cell has an isotropic response, witnessed at once
for all mean strains. D is the positive definite solid stiffness. -/
def pair (c : Cell d) (D : Tensor d) (K M : ℝ) : Prop :=
  ∃ T, response c .void D T ∧ isotropic T K M

/-- One sequence at varying solid fraction. It is chosen before any
bulk penalty. Every term contains both phases. -/
def corner (D : Tensor d) (μ : ℝ) (c : ℕ → Cell d) (K M : ℕ → ℝ) : Prop :=
  (∀ n, 0 < (c n).frac ∧ (c n).frac < 1 ∧
    pair (c n) D (K n) (M n) ∧ 0 < K n ∧ 0 < M n ∧ M n < μ) ∧
  Tendsto (fun n => (c n).frac) atTop (𝓝 1) ∧
  Tendsto K atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 μ)

/-- Exact incompressibility of the solid is a hard constraint on
the total strain there. The strain is still compatible on the whole
cell. The infimum need not be attained. -/
def incompressible (c : Cell 2) (μ K M : ℝ) : Prop :=
  ∃ T : Tensor 2, isotropic T K M ∧
    ∀ F, IsGLB {r : ℝ | ∃ z : Field 2, strain c F z ∧
      (∀ᵐ x ∂c.avg, x ∈ c.solid → trace (z x) = 0) ∧
      r = ∫ x in c.solid, 2 * μ * ⟪z x, z x⟫_ℝ ∂c.avg} (quad T F)

end Milton.Porous
