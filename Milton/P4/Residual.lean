import Milton.P4.Energy

/-!
# Error required of the conducting core

The weak current test needs accuracy on the discarded phase as well.
We keep the two errors separate until after testing.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

variable (M : Submodule ℂ W) [M.HasOrthogonalProjection]

def rest (v : W) := v - M.starProjection v

theorem rest_sq (v : W) : ‖rest M v‖^2 = ‖v‖^2 - ‖M.starProjection v‖^2 := by
  rw [rest, norm_sub_sq_real, proj_sq]
  ring

theorem proj_norm (v : W) : ‖M.starProjection v‖ ≤ ‖v‖ := by
  have hh := sq_nonneg ‖rest M v‖
  rw [rest_sq] at hh
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem rest_norm (v : W) : ‖rest M v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rest_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem pair_le (v w : W) : ⟪v,w⟫_ℝ ≤ ‖v‖ * ‖w‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem diff_sq (v w : W) : ‖v-w‖^2 ≤ 2 * (‖v‖^2 + ‖w‖^2) := by
  have h := sq_nonneg ‖v+w‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  linarith only [h]

theorem sum_sq (v w : W) : ‖v+w‖^2 ≤ 2 * (‖v‖^2 + ‖w‖^2) := by
  simpa only [sub_neg_eq_add, norm_neg] using diff_sq v (-w)

/-- Quantitative information about one column of the three trial matrices. -/
structure Accurate (b t L : ℝ) (i : Ix) (D U J : W) : Prop where
  grad : D ∈ G
  div : J ∈ Gᗮ
  sizeD : ‖D‖ ≤ L
  sizeU : ‖U‖ ≤ L
  lostD : ‖rest M D‖^2 ≤ L*b
  lostU : ‖rest M U‖^2 ≤ L*b
  core : ‖M.starProjection (candidate M b t i D - t • U)‖ ≤ b
  matchJ : ‖J - t • M.starProjection U‖ ≤ L*b
  lostJ : ‖rest M J‖ ≤ b^2

variable {M} {b t L : ℝ} {i : Ix} {D U J : W}

theorem Accurate.full_error (h : Accurate M b t L i D U J) (hb : 0 < b) (hL : 1 ≤ L) :
    ‖discrepancy M b t i D J‖ ≤ 5 * L * b := by
  have h₁ := h.core
  rw [map_sub, proj_smul] at h₁
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub (M.starProjection (candidate M b t i D))
      (t • M.starProjection U) J)
  rw [norm_sub_rev (t • M.starProjection U) J] at h₂
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h₁, h₂, h.matchJ, mul_le_mul_of_nonneg_left h.sizeD hb.le,
    mul_le_mul_of_nonneg_right hL hb.le]

theorem Accurate.thin_error (h : Accurate M b t L i D U J)
    (hb : 0 < b) (hf : b ≤ 1) (hL : 1 ≤ L) :
    ‖rest M (discrepancy M b t i D J)‖^2 ≤ 10 * L * b^3 := by
  have he : rest M (discrepancy M b t i D J) =
      b • rest M D - (2:ℝ) • rest M J := by
    simp only [rest, discrepancy, map_add, map_sub, proj_smul, proj_twice]
    module
  rw [he]
  refine (diff_sq _ _).trans ?_
  rw [sq_smul, sq_smul]
  have hj := pow_le_pow_left₀ (norm_nonneg _) h.lostJ 2
  have hbl := mul_le_mul_of_nonneg_left (hf.trans hL) (pow_nonneg hb.le 3)
  linarith only [hj, mul_le_mul_of_nonneg_left h.lostD (sq_nonneg b), hbl]

theorem Accurate.loss_bound (h : Accurate M b t L i D U J)
    (hb : 0 < b) (hf : b ≤ 1) (hL : 1 ≤ L) :
    loss M b (discrepancy M b t i D J) ≤ 45 * L^2 * b^2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h.full_error hb hL) 2
  have h₂ : ‖rest M (discrepancy M b t i D J)‖^2 / (b/2) ≤ 20 * L * b^2 := by
    rw [div_le_iff₀ (half_pos hb)]
    linarith only [h.thin_error hb hf hL]
  unfold loss
  refine (add_le_add h₁ h₂).trans ?_
  have hL' : L ≤ L^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hL' (sq_nonneg b)]

def reference (t : ℝ) (i : Ix) (D U : W) : W :=
  t • dir i + D - t • U

theorem dir_norm (i : Ix) : ‖dir i‖ = 1 := by
  have h := dir_sq i
  nlinarith [norm_nonneg (dir i)]

theorem Accurate.reference_bound (h : Accurate M b t L i D U J)
    (ht : |t| ≤ 1) (hL : 1 ≤ L) :
    ‖reference t i D U‖ ≤ 3 * L := by
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_smul, norm_smul, dir_norm, Real.norm_eq_abs]
  linarith only [ht, hL, h.sizeD, h.sizeU, mul_le_mul_of_nonneg_right ht (norm_nonneg U)]

theorem Accurate.lost_reference (h : Accurate M b t L i D U J)
    (hb : 0 < b) (ht : |t| ≤ 1) (hL : 1 ≤ L) (hi : ‖rest M (dir i)‖^2 ≤ b) :
    ‖rest M (reference t i D U)‖^2 ≤ 10 * L * b := by
  have he : rest M (reference t i D U) =
      t • rest M (dir i) + rest M D - t • rest M U := by
    simp only [rest, reference, map_add, map_sub, proj_smul]
    module
  rw [he]
  refine (diff_sq _ _).trans ?_
  have ha := sum_sq (t • rest M (dir i)) (rest M D)
  rw [sq_smul] at ha ⊢
  have ht' : t^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  linarith only [ha, hi, h.lostD, h.lostU, mul_le_mul_of_nonneg_right ht'
    (sq_nonneg ‖rest M (dir i)‖), mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖rest M U‖),
    mul_le_mul_of_nonneg_right hL hb.le]

theorem Accurate.weak_column (h : Accurate M b t L i D U J)
    (hb : 0 < b) (ht : |t| ≤ 1) (hL : 1 ≤ L) (hi : ‖rest M (dir i)‖^2 ≤ b) :
    ‖reference t i D U‖^2 - 16 * L * b ≤ ‖M.starProjection (first M i)‖^2 / b^2 := by
  let v := reference t i D U
  let w := M.starProjection (candidate M b t i D - t • U)
  have he : b⁻¹ • M.starProjection (first M i) = M.starProjection v - w := by
    simp only [v, w, reference, candidate, map_sub, map_add, proj_smul]
    abel
  have hh := h.lost_reference hb ht hL hi
  rw [rest_sq] at hh
  have hw : ‖w‖ ≤ b := h.core
  have hiw := (pair_le (M.starProjection v) w).trans
    (mul_le_mul ((proj_norm _ _).trans (h.reference_bound ht hL)) hw (norm_nonneg _)
      (by linarith))
  rw [div_eq_inv_mul, ← inv_pow, ← sq_smul, he, norm_sub_sq_real]
  change ‖v‖^2 - 16 * L * b ≤ _
  change ‖v‖^2 - ‖M.starProjection v‖^2 ≤ 10 * L*b at hh
  linarith only [hiw, hh, sq_nonneg ‖w‖]

end Milton.P4.Spatial
