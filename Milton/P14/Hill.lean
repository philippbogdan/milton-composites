import Milton.P14.Harmonic
import Milton.P14.Shift
import Milton.Common.LayerFamilies
import Milton.Common.Signed

/-!
Both hydrostatic exclusions hold on the entire pair closure.
The signs reverse the order of the two shear eigenvalues.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {f κ₁ μ₁ κ₂ μ₂ m K M : ℝ} {p : Pair d} {σ : Sign}

theorem hydro_exclusion (hd : d = 2 ∨ d = 3) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hk₂ : 0 < κ₂) (hm : 0 < m)
    (hm₁ : power σ (2*m) ≤ power σ (2*μ₁))
    (hm₂ : power σ (2*m) ≤ power σ (2*μ₂))
    (hp : p ∈ pairs (twoPhase d κ₁ μ₁ κ₂ μ₂ f)) :
    power σ (d * shifted f κ₁ κ₂ (bulkShift d m)) ≤ bulkRead σ p := by
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs := bulkShift_pos hd' hm
  rw [← shifted_mul hf hk₁ hk₂ hs hd₀, ← shifted_power σ hf (mul_pos hd₀ hk₁)
    (mul_pos hd₀ hk₂) (mul_pos hd₀ hs)]
  apply closure_minimal _ (isClosed_le continuous_const (continuous_bulkRead σ)) hp
  rintro _ ⟨L,W,hW,he⟩
  apply (he.2 σ (hydro d)).2
  rintro _ ⟨z,hz,hi,rfl⟩
  exact lower_hydro_trial hd hk₁ hk₂ (power_pos σ (by positivity : 0 < 2*m))
    (power_pos σ (mul_pos hd₀ hs)) (signed_shift hd' σ hm) hm₁ hm₂ hW hz hi

theorem admitted_bulk (hd : d = 2 ∨ d = 3) (hf : f ∈ Icc (0 : ℝ) 1)
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂)
    (h : admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f) K M) :
    K ∈ Icc (shifted f κ₁ κ₂ (bulkShift d (min μ₁ μ₂)))
      (shifted f κ₁ κ₂ (bulkShift d (max μ₁ μ₂))) := by
  have hd' : 0 < d := by omega
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd'
  have hg := (twoPhase_good_stable hd' hk₁ hμ₁ hk₂ hμ₂ f).1
  obtain ⟨p,hp,hi⟩ := h
  have hinv := (bounds_of_good hg).2.1 p hp
  have hl := lt_min hμ₁ hμ₂
  have hu : 0 < max μ₁ μ₂ := hμ₁.trans_le (le_max_left ..)
  have lo := hydro_exclusion (σ := .plus) hd hf hk₁ hk₂ hl
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num : (0 : ℝ) ≤ 2)) hp
  have hi' := hydro_exclusion (σ := .minus) hd hf hk₁ hk₂ hu
    (inv_anti₀ (by positivity : 0 < 2 * μ₁)
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num : (0 : ℝ) ≤ 2)))
    (inv_anti₀ (by positivity : 0 < 2 * μ₂)
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0 : ℝ) ≤ 2))) hp
  simp only [isotropic_bulkRead hd' hinv hi, power] at lo hi'
  have hK := (isotropic_positive hd hinv.1 hi).1
  have hpos := mul_pos hd₀ (shifted_pos hf hk₁ hk₂ (bulkShift_pos (show 2 ≤ d by omega) hu))
  exact ⟨le_of_mul_le_mul_left lo hd₀,
    le_of_mul_le_mul_left ((inv_le_inv₀ hpos hK).mp hi') hd₀⟩

end Milton.P14
