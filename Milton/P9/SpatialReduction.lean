import Milton.P9.SpatialAxes
import Milton.P9.PlanarAxes
import Milton.P9.AffineTrial
import Milton.P9.RigidChange
import Milton.P9.TrialEstimate
import Milton.Common.Isotropic

/-! A single congruence puts all basis stresses in the required position.
One-mode release needs only a finite-bar trial. Prescribing an entire
kernel uses the stronger construction giving a common exterior. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds Milton.P8
open scoped Matrix InnerProductSpace
variable {d : ℕ}

/-- The identity and a nonzero shear cannot lie on the same line.
This is the argument of RigidContact.release in all dimensions d ≥ 2. -/
theorem perp_ne_bot (hd : 2 ≤ d) (e : V d) :
    (Submodule.span ℝ {e})ᗮ ≠ ⊥ := by
  intro he
  have ht := Submodule.orthogonal_eq_bot_iff.mp he
  obtain ⟨F,hF,hne⟩ := exists_shear hd
  have hs (x : V d) : x ∈ Submodule.span ℝ {e} := by rw [ht]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hs (eye d))
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (hs F)
  have hb' : b ≠ 0 := by rintro rfl; exact hne (by simpa using hb.symm)
  rw [← eye_inner, ← hb, real_inner_smul_right] at hF
  have ho := (mul_eq_zero.mp hF).resolve_left hb'
  have hid : ⟪eye d,eye d⟫_ℝ = 0 := by
    calc
      _ = ⟪eye d,a • e⟫_ℝ := by rw [ha]
      _ = 0 := by erw [real_inner_smul_right (eye d) e a, ho, mul_zero]
  rw [eye_inner, trace_eye] at hid
  have : d = 0 := by exact_mod_cast hid
  omega

theorem trial_spatial_of_bars (hd : 2 ≤ d) (h : SpatialBars d)
    (hbar : ∀ e : V d, BarsAvailable (Submodule.span ℝ {e})ᗮ → TrialAvailable e)
    (e : V d) : TrialAvailable e := by
  obtain ⟨A,B,hab,hb⟩ := spatial_axes hd h _ (perp_ne_bot hd e)
  have heq : stressSpace hab (Submodule.span ℝ {e})ᗮ =
      (Submodule.span ℝ {pullback A e})ᗮ := by
    ext S
    obtain ⟨H,rfl⟩ := (stressEquiv hab).surjective S
    exact (mem_stressSpace hab _ H).symm.trans (perp_stress_iff hab e H)
  rw [heq] at hb
  exact TrialAvailable.pull hab (hbar _ hb)

theorem porousFrames_spatial_of_bars (hd : 2 ≤ d) (h : SpatialBars d)
    (hbar : ∀ e : V d, BarsAvailable (Submodule.span ℝ {e})ᗮ → TrialAvailable e)
    (e : V d) (ε : ℝ) (hε : 0 < ε) : ∃ c K, PorousFrame e ε c K :=
  (trial_spatial_of_bars hd h hbar e).porous ε hε

theorem exterior_spatial_of_bars (hd : 2 ≤ d) (h : SpatialBars d)
    (hbar : ∀ R : Submodule ℝ (V d), BarsAvailable R → ExteriorAvailable .void R)
    (R : Submodule ℝ (V d)) (hR : R ≠ ⊥) : ExteriorAvailable .void R := by
  obtain ⟨A,B,hab,hb⟩ := spatial_axes hd h R hR
  exact exterior_pull hab (mem_stressSpace hab R) (hbar _ hb)

end Milton.P9
