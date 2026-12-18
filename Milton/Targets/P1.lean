import Milton.Defs.P1

namespace Milton.P1
open Milton.Transport Milton.Planar

/-- A strict gap at the specified rational mean for two admissible wells. -/
def Answer : Prop :=
  ∃ (L : Bool → X 2 4 → ℝ) (k : ℝ), (∀ b, PD (L b)) ∧
    QW (wells L k) mean < RW (wells L k) mean

end Milton.P1
