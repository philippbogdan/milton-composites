import Milton.P8.ExteriorFacts
import Milton.P8.Isolated

/-! The full and zero ranges have direct realizations in both phases.
Only the proper nonzero ranges require a framework construction. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic

def PorousExteriors : Prop :=
  ∀ {d : ℕ}, dimOK d → ∀ R : Submodule ℝ (V d), R ≠ ⊥ → R ≠ ⊤ →
    ExteriorAvailable .void R

theorem all_exteriors (hp : PorousExteriors) (hr : RigidContact)
    {d : ℕ} (hd : dimOK d) (p : Phase) (R : Submodule ℝ (V d)) : ExteriorAvailable p R := by
  by_cases hb : R = ⊥
  · rw [hb]
    exact exterior_bot hd p
  by_cases ht : R = ⊤
  · rw [ht]
    exact top_exterior p
  cases p with
  | void => exact hp hd R hb ht
  | rigid => exact hr.exterior hd hb ht

end Milton.P8
