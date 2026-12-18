import Milton.P8.Isotropic
import Milton.P8.PositiveMoment
import Milton.P8.Dual

/-!
Construct explicit interior data for simultaneous realization.
One positive definite moment is enough. The upper tensor need not be
isotropic, and all estimates are for the complete quadratic forms.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8
open scoped InnerProductSpace

variable {d : ℕ} {D R M : Tensor d} {κ μ f t : ℝ}

private theorem inverse_le (hM : pd M) {q : ℝ} (hq : 0 < q) (Y : V d) :
    quad (M + q • ContinuousLinearMap.id ℝ (V d)).inverse Y ≤ ‖M.inverse‖ * ⟪Y,Y⟫_ℝ := by
  let A := M + q • ContinuousLinearMap.id ℝ (V d)
  let X := A.inverse Y
  have hA : pd A := psd_add_pd (pd_psd hM) (pd_smul hq pd_id)
  have hX : A X = Y := apply_inverse hA Y
  have hle : quad M X ≤ quad A X := by
    rw [quad_add, quad_smul, quad_id]
    exact le_add_of_nonneg_right (mul_nonneg hq.le real_inner_self_nonneg)
  have ha : quad A X = ⟪X,Y⟫_ℝ := by rw [quad, hX]
  have hb : quad A.inverse Y = ⟪X,Y⟫_ℝ := real_inner_comm _ _
  calc
    _ ≤ quad M.inverse Y := by
      change quad A.inverse Y ≤ _
      rw [hb]
      linarith only [ha, hle, fenchel hM X Y]
    _ ≤ ‖Y‖ * ‖M.inverse Y‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖Y‖ * (‖M.inverse‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left (M.inverse.le_opNorm Y) (norm_nonneg Y)
    _ = _ := by rw [real_inner_self_eq_norm_sq]; ring

private theorem upper_symm (hR : root D R) (hM : pd M) (hq : 0 < ratio f) :
    selfAdj (upper R f M) := by
  let I := ContinuousLinearMap.id ℝ (V d)
  let A := M + ratio f • I
  have hA : pd A := psd_add_pd (pd_psd hM) (pd_smul hq pd_id)
  have hB : selfAdj (I - ratio f • A.inverse) :=
    selfAdj_sub selfAdj_id (selfAdj_smul _ (inverse_pd hA).1)
  intro X Y
  change ⟪X, R ((I - ratio f • A.inverse) (R Y))⟫_ℝ =
    ⟪R ((I - ratio f • A.inverse) (R X)),Y⟫_ℝ
  rw [hR.1.1, hB, hR.1.1 _ Y]

/-- A quantitative lower estimate for the upper response near unit fraction. -/
theorem upper_ge_solid (hR : root D R) (hM : pd M) (hq : 0 < ratio f) (F : V d) :
    (1 - ratio f * ‖M.inverse‖) * quad D F ≤ quad (upper R f M) F := by
  have he : quad D F = ⟪R F,R F⟫_ℝ := by rw [quad, ← hR.2, hR.1.1]
  let A := M + ratio f • ContinuousLinearMap.id ℝ (V d)
  have hu : quad (upper R f M) F = ⟪R F,R F⟫_ℝ - ratio f * quad A.inverse (R F) := by
    change ⟪F, R (R F - ratio f • A.inverse (R F))⟫_ℝ = _
    rw [hR.1.1, inner_sub_right, v_inner_smul_right, quad]
  rw [he,hu]
  have hb : quad A.inverse (R F) ≤ ‖M.inverse‖ * ⟪R F,R F⟫_ℝ := inverse_le hM hq _
  linarith only [mul_le_mul_of_nonneg_left hb hq.le]

/-- Parameter t is the relative residual bulk and the relative shear loss. -/
def target (d : ℕ) (κ μ t : ℝ) := iso d (t * κ) ((1-t) * μ)

theorem target_pd (d : ℕ) (hk : 0 < κ) (hm : 0 < μ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    pd (target d κ μ t) :=
  iso_pd d (mul_pos ht hk) (mul_pos (by linarith) hm)

theorem target_le (hi : isotropic D κ μ) (hk : 0 < κ) (ht : t ≤ 1/2) (F : V d) :
    quad (target d κ μ t) F ≤ (1 - t) * quad D F := by
  rw [target, (iso_isotropic _ _ _).2, hi.2]
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*t by linarith) hk.le) (sq_nonneg (trace F))
  apply sub_nonneg.mp
  convert hn using 1
  ring

theorem target_strict (hi : isotropic D κ μ) (hk : 0 < κ) (hm : 0 < μ)
    (hR : root D R) (hmom : M ∈ moments .void R) (hM : pd M)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hq : 0 < ratio f) (hsmall : ratio f * ‖M.inverse‖ < t) :
    strictBound .void D f (target d κ μ t) := by
  have hp := target_pd d hk hm ht ht'
  refine ⟨pd_psd hp, R, M, hR, hmom, selfAdj_sub (upper_symm hR hM hq) hp.1, ?_⟩
  intro F hn
  rw [quad_sub]
  exact sub_pos.mpr ((target_le hi hk ht' F).trans_lt
    ((mul_lt_mul_of_pos_right (sub_lt_sub_left hsmall 1) ((hi.pd hk hm).2 F hn)).trans_le
      (upper_ge_solid hR hM hq F)))

/-- An explicit choice of the solid fraction. -/
def frameFraction (M : Tensor d) (t : ℝ) := 1 / (1 + t / (2 * (1 + ‖M.inverse‖)))

theorem frameFraction_bounds (M : Tensor d) (ht : 0 < t) :
    0 < frameFraction M t ∧ frameFraction M t < 1 ∧
    0 < ratio (frameFraction M t) ∧ ratio (frameFraction M t) * ‖M.inverse‖ < t := by
  let q := t / (2 * (1 + ‖M.inverse‖))
  have hq : 0 < q := by unfold q; positivity
  have h : ratio (frameFraction M t) = q := by
    change (1 - 1/(1+q)) / (1/(1+q)) = q
    field_simp
    ring
  rw [h]
  refine ⟨by unfold frameFraction; positivity, (div_lt_one (by positivity)).mpr ?_, hq, ?_⟩
  · exact lt_add_of_pos_right _ hq
  · have he : q * (2 * (1 + ‖M.inverse‖)) = t := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left (by linarith [norm_nonneg M.inverse] :
      ‖M.inverse‖ < 2 * (1 + ‖M.inverse‖)) hq).trans_eq he

end Milton.P9
