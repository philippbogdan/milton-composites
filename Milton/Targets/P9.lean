import Milton.Defs.Porous

namespace Milton.P9
open Milton.Elastic Milton.Porous

/-- The same isotropic specimens approach zero bulk and full shear.
The solid is fixed, with arbitrary finite positive bulk and shear. -/
def Answer : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ κ μ : ℝ, 0 < κ → 0 < μ →
    ∃ D : Tensor d, pd D ∧ isotropic D κ μ ∧
      ∃ c K M, corner D μ c K M

end Milton.P9
