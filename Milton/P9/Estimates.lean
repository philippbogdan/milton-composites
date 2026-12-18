import Milton.Targets.P10
import Milton.P8.Endpoints
import Milton.P8.Isotropic
import Milton.P8.Regression

/-! Elementary upper bounds and nonattainment for every individual cell.
No geometric regularity or choice of the period lattice is used. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Porous Milton.P8 Filter
open scoped InnerProductSpace Topology

variable {d : ℕ} {c : Cell d} {D : Tensor d} {κ μ k m : ℝ}

/-- The shear loss is at least the loss of solid volume. -/
theorem shear_affine (hd : 2 ≤ d) (hi : isotropic D κ μ) (h : pair c D k m) :
    m ≤ c.frac * μ := by
  obtain ⟨T,hr,ht⟩ := h
  obtain ⟨F,hf,hn⟩ := exists_shear hd
  have hq := response_affine hr F
  rw [ht.quad_shear hf, hi.quad_shear hf] at hq
  have hp := mul_pos (show (0:ℝ)<2 by norm_num) (real_inner_self_pos.mpr hn)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hq]

/-- The hydrostatic upper bound includes the solid volume fraction. -/
theorem bulk_affine (hd : 0 < d) (hi : isotropic D κ μ) (h : pair c D k m) :
    k ≤ c.frac * κ := by
  obtain ⟨T,hr,ht⟩ := h
  have hq := response_affine hr (eye d)
  rw [ht.quad_eye, hi.quad_eye, ← mul_assoc] at hq
  exact le_of_mul_le_mul_right hq (sq_pos_of_pos (Nat.cast_pos.mpr hd))

theorem moduli_nonneg (hd : 2 ≤ d) (hp : pd D) (h : pair c D k m) :
    0 ≤ k ∧ 0 ≤ m := by
  obtain ⟨T,hr,ht⟩ := h
  exact ht.nonneg hd (response_psd hp hr)

theorem bulk_full (hd : 0 < d) (hp : pd D) (hi : isotropic D κ μ) (h : pair c D k m)
    (hf : c.frac = 1) : k = κ := by
  obtain ⟨T,hr,ht⟩ := h
  rw [response_one hp hr hf] at ht
  exact mul_right_cancel₀ (sq_pos_of_pos (Nat.cast_pos.mpr hd : 0 < (d:ℝ))).ne'
    (ht.quad_eye.symm.trans hi.quad_eye)

/-- No individual isotropic cell reaches the corner objective for p>0. -/
theorem penalty_lt (hd : 2 ≤ d) (hk : 0 < κ) (hm : 0 < μ) (hp : pd D)
    (hi : isotropic D κ μ) (h : pair c D k m) {p : ℝ} (hpos : 0 < p) :
    m - p * k < μ := by
  have hu := shear_affine hd hi h
  rcases (frac_le_one c).eq_or_lt with hf | hf
  · have he := bulk_full (by omega) hp hi h hf
    rw [hf, one_mul] at hu
    rw [he]
    exact lt_of_lt_of_le (sub_lt_self _ (mul_pos hpos hk)) hu
  · have hstrict : m < μ := hu.trans_lt (mul_lt_of_lt_one_left hm hf)
    have hk' := (moduli_nonneg hd hp h).1
    exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hpos.le hk')) hstrict

/-- The same sequence is used for every penalty. -/
theorem penalty_tendsto {cells : ℕ → Cell d} {K M : ℕ → ℝ}
    (h : corner D μ cells K M) (p : ℝ) :
    Tendsto (fun n => M n - p * K n) atTop (𝓝 μ) := by
  simpa using h.2.2.2.sub (h.2.2.1.const_mul p)

end Milton.P9
