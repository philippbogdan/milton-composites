import Milton.Common.Isotropic
import Milton.P8.Tensor

/-! Isotropic tensors in the operational normalization of Problem 8. -/
noncomputable section
namespace Milton
open Elastic
open scoped InnerProductSpace

variable {d : ℕ} {C : Tensor d} {κ μ : ℝ}

namespace Elastic

theorem eye_ne_zero (hd : 0 < d) : eye d ≠ 0 := by
  apply real_inner_self_pos.mp
  rw [eye_inner, trace_eye]
  exact Nat.cast_pos.mpr hd

theorem isotropic.eq_iso (h : isotropic C κ μ) : C = iso d κ μ :=
  P8.tensor_ext h.1 (iso_isotropic _ _ _).1 fun F =>
    (h.2 F).trans ((iso_isotropic _ _ _).2 F).symm

theorem isotropic.apply (h : isotropic C κ μ) (F : V d) :
    C F = (2 * μ) • F + ((κ - 2 * μ / d) * trace F) • eye d := by
  rw [h.eq_iso, iso_apply]

theorem isotropic.apply_eye (h : isotropic C κ μ) :
    C (eye d) = ((d : ℝ) * κ) • eye d := by
  rw [h.apply, trace_eye, ← add_smul]
  by_cases hd : (d : ℝ) = 0
  · have h0 : eye d = 0 := by
      by_contra he
      have hp := real_inner_self_pos.mpr he
      rw [eye_inner, trace_eye, hd] at hp
      exact lt_irrefl _ hp
    simp [h0]
  congr 1
  field_simp
  ring

theorem isotropic.apply_shear (h : isotropic C κ μ) {F : V d} (ht : trace F = 0) :
    C F = (2 * μ) • F := by
  rw [h.apply, ht, mul_zero, zero_smul, add_zero]

theorem isotropic.nonneg (h : isotropic C κ μ) (hd : 2 ≤ d) (hc : psd C) :
    0 ≤ κ ∧ 0 ≤ μ := by
  obtain ⟨F, hF, hn⟩ := exists_shear hd
  have hk := hc.2 (eye d)
  have hm := hc.2 F
  rw [h.quad_eye] at hk
  rw [h.quad_shear hF, mul_comm (2:ℝ) μ, mul_assoc] at hm
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨nonneg_of_mul_nonneg_left hk (sq_pos_of_pos hd'),
    nonneg_of_mul_nonneg_left hm (mul_pos (by norm_num) (real_inner_self_pos.mpr hn))⟩

theorem isotropic.pos (h : isotropic C κ μ) (hd : 2 ≤ d) (hc : Elastic.pd C) :
    0 < κ ∧ 0 < μ := by
  obtain ⟨F, hF, hn⟩ := exists_shear hd
  have hk := hc.2 (eye d) (eye_ne_zero (by omega))
  have hm := hc.2 F hn
  rw [h.quad_eye] at hk
  rw [h.quad_shear hF, mul_comm (2:ℝ) μ, mul_assoc] at hm
  exact ⟨pos_of_mul_pos_left hk (sq_nonneg _),
    pos_of_mul_pos_left hm (mul_nonneg (by norm_num) real_inner_self_nonneg)⟩

theorem isotropic.psd (h : isotropic C κ μ) (hk : 0 ≤ κ) (hm : 0 ≤ μ) : psd C := by
  refine ⟨h.1, fun F => ?_⟩
  rw [h.2]
  by_cases hd : (d : ℝ) = 0
  · rw [hd, div_zero, sub_zero]
    exact add_nonneg (mul_nonneg (by positivity) real_inner_self_nonneg)
      (mul_nonneg hk (sq_nonneg _))
  have hd' : 0 < (d : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd)
  have ht : 0 ≤ ⟪F,F⟫_ℝ - trace F ^ 2 / d :=
    sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by rw [mul_comm]; exact trace_sq_le F))
  have hp := add_nonneg (mul_nonneg (show 0 ≤ 2 * μ by positivity) ht)
    (mul_nonneg hk (sq_nonneg (trace F)))
  convert hp using 1
  ring

theorem iso_psd_iff (hd : 2 ≤ d) : psd (iso d κ μ) ↔ 0 ≤ κ ∧ 0 ≤ μ :=
  ⟨(iso_isotropic _ _ _).nonneg hd, fun h => (iso_isotropic _ _ _).psd h.1 h.2⟩

theorem iso_pd_iff (hd : 2 ≤ d) : pd (iso d κ μ) ↔ 0 < κ ∧ 0 < μ :=
  ⟨(iso_isotropic _ _ _).pos hd, fun h => iso_pd _ h.1 h.2⟩

theorem iso_comp_apply (hd : 0 < d) (k m a b : ℝ) (F : V d) :
    iso d k m (iso d a b F) = iso d (d*k*a) (2*m*b) F := by
  rw [iso_apply F a b, map_add, map_smul, map_smul, (iso_isotropic d k m).apply_eye,
    iso_apply F, iso_apply F, smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  congr 2
  · ring
  · field_simp
    ring

end Elastic

namespace P8

theorem isotropic_root (hd : 0 < d) (h : isotropic C κ μ) (hk : 0 < κ) (hm : 0 < μ) :
    root C (iso d (Real.sqrt (d * κ) / d) (Real.sqrt (2 * μ) / 2)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨iso_pd _ (by positivity) (by positivity), fun F => ?_⟩
  rw [iso_comp_apply hd, h.eq_iso]
  have ha : (d : ℝ) * (Real.sqrt (d * κ) / d) * (Real.sqrt (d * κ) / d) = κ := by
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (d:ℝ) * κ by positivity)]
  have hb : (2:ℝ) * (Real.sqrt (2 * μ) / 2) * (Real.sqrt (2 * μ) / 2) = μ := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * μ by positivity)]
  rw [ha, hb]

theorem isotropic_inverse (hd : 0 < d) (h : isotropic C κ μ) (hk : 0 < κ) (hm : 0 < μ) :
    isotropic C.inverse (1 / ((d:ℝ)^2 * κ)) (1 / (4 * μ)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  suffices heq : C.inverse = iso d (1 / ((d:ℝ)^2 * κ)) (1 / (4 * μ)) by
    rw [heq]
    exact iso_isotropic _ _ _
  apply ContinuousLinearMap.ext
  intro F
  apply pd_injective (h.pd hk hm)
  rw [apply_inverse (h.pd hk hm), h.eq_iso, iso_comp_apply hd]
  have ha : (d:ℝ) * κ * (1 / ((d:ℝ)^2 * κ)) = 1 / d := by field_simp
  have hb : 2 * μ * (1 / (4 * μ)) = 1 / 2 := by field_simp; ring
  rw [ha, hb, iso_apply]
  norm_num

end P8
end Milton
