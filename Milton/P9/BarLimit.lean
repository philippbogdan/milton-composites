import Milton.P9.BarFixedTrial
import Milton.P8.FieldLimit
import Milton.P8.Forced
import Milton.P8.Exterior

/-! Passing to actual equilibrium stresses and imposing the required
space of allowed stress means. The displayed infima are over fields
with whole-period displacements. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace
variable {d : ℕ} {R : Submodule ℝ (V d)} {ε : ℝ} {c : Cell d} {K : Set (X d)}

namespace FixedTrial
variable (h : FixedTrial R ε c K)
include h

theorem strain_inf (E : V d) (hE : E ∈ Rᗮ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ z, strain c E z ∧ (∫ x in c.solid, ‖z x‖^2 ∂c.avg) ≤ δ := by
  obtain ⟨w,hw,hp,_,hb⟩ := h.release E hE δ hδ
  exact ⟨trialStrain E w,strain_smooth c E (hw.of_le (by simp)) hp,hb⟩

theorem recovery (H : V d) (hH : H ∈ R) :
    ∃ y, dual c .void H y ∧ (∀ᵐ x ∂c.avg, x ∈ K → y x = H) ∧
      (∫ x, ‖y x - H‖^2 ∂c.avg) ≤ ε * ‖H‖^2 := by
  obtain ⟨z,hz,hc,he,hk,hb⟩ := h.recover H hH
  have hs (n : ℕ) : primal c .rigid H (z n) :=
    stress_smooth c H (hz n).1 (hz n).2.1 (hz n).2.2.1 (hz n).2.2.2
  obtain ⟨y,hy,hu,hk',hb'⟩ := Transport.primal_closed_bounds (p := .rigid) (c := c)
    (H := H) (z := z) (K := K) hs hc (Eventually.of_forall he)
    (Eventually.of_forall fun x hx => Eventually.of_forall fun n => hk n x hx) hb
  exact ⟨y,⟨hy,hu⟩,hk',hb'⟩

theorem exterior (hd : dimOK d) : Exterior .void R ε c K :=
  ⟨h.openK,h.inside,h.solid,h.large,fun _ => h.finite hd,
    forced_of_inf h.strain_inf,h.recovery⟩

end FixedTrial
end Milton.P9
