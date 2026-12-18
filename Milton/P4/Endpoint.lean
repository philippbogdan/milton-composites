import Milton.P4.Bands
import Milton.P4.Closure

/-!
Completion of the uniform signed-area estimate with a single
absolute constant for all shares, normals, and depths.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β δ R : ℝ} {s : Sample (Label b)}

theorem clipped_bound (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (R : ℝ) :
    (clipped b δ R - clipped b δ δ) / δ^13 ≤ 2*δ := by
  have h₁ : 0 ≤ clipped b δ δ := le_min (by positivity) (by positivity)
  have h₂ : clipped b δ R ≤ 2*δ^20 := min_le_right _ _
  rw [div_le_iff₀ (pow_pos hδ _)]
  linarith only [h₁,h₂,pow_le_pow_of_le_one hδ.le hδ' (by decide : 14 ≤ 20)]

set_option maxRecDepth 4096 in
theorem count_term (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : b ≤ δ^1000)
    {n : ℕ} (hn : 2^n*δ ≤ 4*tailScale b) :
    (n:ℝ)*(Real.sqrt b/δ^230) ≤ 128*δ := by
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hδ _)]
  apply (count_bound hb hδ hδ' h hn).trans
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ' (by decide)) (by positivity)

theorem Control.area_le (h : Control t β s) (hδ : 0 < δ) (hδ' : δ < 1/10^7)
    (hb : b ≤ δ^1000) :
    s.E (badArea t) ≤ 10^70 * δ := by
  have hδ₁ : δ ≤ 1 := by linarith
  have hi := h.valid.mono (initial_band t hδ hδ₁)
  rw [E_add, E_mul, E_add, E_const] at hi
  change s.E (badArea t) ≤ δ * (1 + coreU t s) + s.E (unresolved t δ δ) at hi
  obtain ⟨n,hn,hu,_⟩ := scale_index (y := 2*tailScale b) hδ
    (by linarith [tailScale_ge h.hb h.ble.le])
  have hc := count_term h.hb hδ hδ₁ hb (n := n) (by linarith only [hu])
  have hk := clipped_bound h.hb hδ hδ₁ (2^n*δ)
  have he := (h.valid.mono (unresolved_end t δ hn)).trans h.y_tail
  have hs := sqrt_cube h.hb hδ hδ₁ hb
  have hs' : Real.sqrt b ≤ δ := hs.trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ₁ (by decide : 1 ≤ 3))
  linarith only [hδ, hi, hc, hk, he, hs', h.band_sum hδ hδ' hb n,
    mul_le_mul_of_nonneg_left h.coreU_le hδ.le]

theorem uniformArea : UniformArea := by
  refine ⟨10^70, 1/10^7, by positivity, by positivity, ?_⟩
  intro δ b t β s hδ hδ' hb h
  exact h.area_le hδ hδ' hb

end Milton.P4
