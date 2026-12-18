import Milton.Defs.FiniteStrain

namespace Milton.P12
open Milton.FiniteStrain

/-- A sharp mixed bound for all layouts in an explicit finite-strain
experiment. The same horizontal reference stack attains the bound for
each admissible load and for either choice of phase laws. -/
def Answer : Prop :=
  layout stack ∧
  ∀ (ℓ : Law) (J γ : ℝ), 0 < J → J ≤ 1 →
    (∀ S, layout S → ∀ r ∈ costs ℓ S J γ, bound ℓ J γ ≤ r) ∧
    IsLeast (costs ℓ stack J γ) (bound ℓ J γ)

end Milton.P12
