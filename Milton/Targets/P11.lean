import Milton.Defs.Porous

namespace Milton.P11
open Milton.Elastic Milton.Porous

/-- A single measurable sheet, with exact zero bulk and an exactly
incompressible solid. Its shear must strictly exceed four fifths. -/
def Answer : Prop :=
  ∀ μ : ℝ, 0 < μ →
    ∃ (c : Cell 2) (M : ℝ), 0 < c.frac ∧ c.frac < 1 ∧
      4 * μ / 5 < M ∧ incompressible c μ 0 M

/-- A separate, stronger instance at a fixed fraction. -/
def Concrete : Prop :=
  ∀ μ : ℝ, 0 < μ →
    (4 * μ / 5 < 9 * μ / 10) ∧
    ∃ c : Cell 2, c.frac = 19 / 20 ∧ incompressible c μ 0 (9 * μ / 10)

end Milton.P11
