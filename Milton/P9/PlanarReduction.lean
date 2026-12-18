import Milton.P9.PlanarAxes
import Milton.P9.AffineTrial
import Milton.P9.RigidChange
import Milton.P9.TrialEstimate

/-! The two planar reductions with the bar-to-frame constructions
as explicit arguments. Only diagonal bars enter the one-load release. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8
open scoped InnerProductSpace

theorem trial_plane_of_bars (hd : PlaneDiagonal)
    (hbar : ∀ e : V 2, BarsAvailable (Submodule.span ℝ {e})ᗮ → TrialAvailable e)
    (e : V 2) (he : ‖e‖ = 1) : TrialAvailable e := by
  obtain ⟨A,B,hab,h⟩ := diagonal_bars hd he
  exact TrialAvailable.pull hab (hbar _ h)

theorem porousFrames_plane_of_bars (hd : PlaneDiagonal)
    (hbar : ∀ e : V 2, BarsAvailable (Submodule.span ℝ {e})ᗮ → TrialAvailable e)
    (e : V 2) (he : ‖e‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ c K, PorousFrame e ε c K :=
  (trial_plane_of_bars hd hbar e he).porous ε hε

theorem exterior_plane_of_bars (hd : PlaneDiagonal) (hl : PlaneLine)
    (hbar : ∀ R : Submodule ℝ (V 2), BarsAvailable R → ExteriorAvailable .void R)
    (R : Submodule ℝ (V 2)) (hb : R ≠ ⊥) (ht : R ≠ ⊤) : ExteriorAvailable .void R := by
  obtain ⟨A,B,R',hab,hR',hs⟩ := plane_bars hd hl R hb ht
  exact exterior_pull hab hs (hbar R' hR')

end Milton.P9
