import Milton.P8.Convergence
import Mathlib.Tactic.FieldSimp

/-! A Schur complement with an invertible lower block and possibly
singular moment. The independent condition on the sign of T is retained. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {R M T D : Tensor d} {f : ℝ}

/-- The lower block divided by the positive solid fraction. -/
def shifted (M : Tensor d) (f : ℝ) : Tensor d :=
  M + ratio f • ContinuousLinearMap.id ℝ (V d)

theorem ratio_pos (hf : 0 < f) (hf1 : f < 1) : 0 < ratio f :=
  div_pos (sub_pos.mpr hf1) hf

theorem shifted_pd (hm : psd M) (hf : 0 < f) (hf1 : f < 1) :
    pd (shifted M f) :=
  psd_add_pd hm (pd_smul (ratio_pos hf hf1) pd_id)

theorem shifted_quad (M : Tensor d) (f : ℝ) (Y : V d) :
    quad (shifted M f) Y = quad M Y + ratio f * ⟪Y,Y⟫_ℝ := by
  rw [shifted, quad_add, quad_smul, quad_id]

theorem upper_apply (R M : Tensor d) (f : ℝ) (x : V d) :
    upper R f M x = R (R x - ratio f • (shifted M f).inverse (R x)) := rfl

theorem upper_quad (hR : selfAdj R) (M : Tensor d) (f : ℝ) (x : V d) :
    quad (upper R f M) x = ⟪R x,R x⟫_ℝ - ratio f * quad (shifted M f).inverse (R x) := by
  rw [quad, upper_apply, hR, inner_sub_right, v_inner_smul_right]
  rfl

theorem upper_selfAdj (hR : pd R) (hm : psd M) (hf : 0 < f) (hf1 : f < 1) :
    selfAdj (upper R f M) := by
  have hk := (inverse_pd (shifted_pd hm hf hf1)).1
  intro x y
  rw [upper_apply, upper_apply, hR.1 x, ← hR.1 _ y, inner_sub_right, inner_sub_left,
    v_inner_smul_right, v_inner_smul_left, hk]

private theorem complete_scalar (hf : 0 < f) (hf1 : f < 1)
    (u v w x y z : ℝ) :
    u - v + 2 * Real.sqrt (1-f) * w + (1-f) * x + f * y =
    u - ratio f * z - v + f * (y + ratio f * x +
      2 * (Real.sqrt (1-f) / f) * w + (Real.sqrt (1-f) / f)^2 * z) := by
  have hs : Real.sqrt (1-f)^2 = 1-f := Real.sq_sqrt (sub_nonneg.mpr hf1.le)
  rw [div_pow, hs, ratio]
  field_simp
  ring

/-- Exact completion of the block form. No inverse of M or T occurs. -/
theorem schur_identity (hR : pd R) (hm : psd M) (hf : 0 < f) (hf1 : f < 1)
    (T : Tensor d) (Z Y : V d) :
    ⟪Z,Z⟫_ℝ - quad T (R.inverse Z) +
        2 * Real.sqrt (1-f) * ⟪Z,Y⟫_ℝ + (1-f) * ⟪Y,Y⟫_ℝ + f * quad M Y =
      quad (upper R f M - T) (R.inverse Z) +
      f * quad (shifted M f) (Y + (Real.sqrt (1-f) / f) • (shifted M f).inverse Z) := by
  have hk := shifted_pd hm hf hf1
  have hi : quad (shifted M f) ((shifted M f).inverse Z) =
      quad (shifted M f).inverse Z := by
    rw [quad, apply_inverse hk, real_inner_comm, quad]
  rw [quad_sub, upper_quad hR.1, apply_inverse hR, quad_line hk.1, hi,
    shifted_quad, apply_inverse hk, real_inner_comm Z Y]
  exact complete_scalar hf hf1 _ _ _ _ _ _

theorem block_iff_upper (hR : pd R) (hm : psd M) (ht : selfAdj T)
    (hf : 0 < f) (hf1 : f < 1) :
    block R f M T ↔ psd (upper R f M - T) := by
  constructor
  · intro hb
    refine ⟨selfAdj_sub (upper_selfAdj hR hm hf hf1) ht, fun x => ?_⟩
    have h := hb (R x) (-((Real.sqrt (1-f) / f) • (shifted M f).inverse (R x)))
    rw [schur_identity hR hm hf hf1, inverse_apply hR, neg_add_cancel, quad_at_zero,
      mul_zero, add_zero] at h
    exact h
  · intro hu Z Y
    rw [schur_identity hR hm hf hf1]
    exact add_nonneg (hu.2 _) (mul_nonneg hf.le ((pd_psd (shifted_pd hm hf hf1)).2 _))

theorem test_iff_bound (p : Phase) (D : Tensor d) (hf : 0 < f) (hf1 : f < 1)
    (T : Tensor d) : test p D f T ↔ bound p D f T := by
  constructor
  · rintro ⟨ht,R,M,hR,hm,hb⟩
    exact ⟨ht,R,M,hR,hm,(block_iff_upper hR.1 (moment_psd hm) ht.1 hf hf1).mp hb⟩
  · rintro ⟨ht,R,M,hR,hm,hu⟩
    exact ⟨ht,R,M,hR,hm,(block_iff_upper hR.1 (moment_psd hm) ht.1 hf hf1).mpr hu⟩

theorem upper_minimum (hR : pd R) (hm : psd M) (hf : 0 < f) (hf1 : f < 1)
    (x : V d) :
    IsLeast (range fun Y : V d =>
      ⟪R x + Real.sqrt (1-f) • Y,R x + Real.sqrt (1-f) • Y⟫_ℝ + f * quad M Y)
      (quad (upper R f M) x) := by
  have h (Y : V d) :
      ⟪R x + Real.sqrt (1-f) • Y,R x + Real.sqrt (1-f) • Y⟫_ℝ + f * quad M Y =
      quad (upper R f M) x + f * quad (shifted M f)
        (Y + (Real.sqrt (1-f) / f) • (shifted M f).inverse (R x)) := by
    have hs := schur_identity hR hm hf hf1 0 (R x) Y
    rw [quad_zero, sub_zero, sub_zero, inverse_apply hR] at hs
    rw [← quad_id, quad_line selfAdj_id, Real.sq_sqrt (sub_nonneg.mpr hf1.le), quad_id,
      quad_id, ContinuousLinearMap.id_apply, hs]
  constructor
  · refine ⟨-((Real.sqrt (1-f) / f) • (shifted M f).inverse (R x)), ?_⟩
    dsimp only
    rw [h, neg_add_cancel, quad_at_zero, mul_zero, add_zero]
  · rintro _ ⟨Y,rfl⟩
    dsimp only
    rw [h]
    exact le_add_of_nonneg_right (mul_nonneg hf.le ((pd_psd (shifted_pd hm hf hf1)).2 _))

theorem upper_psd (hR : pd R) (hm : psd M) (hf : 0 < f) (hf1 : f < 1) :
    psd (upper R f M) := by
  refine ⟨upper_selfAdj hR hm hf hf1,fun x => ?_⟩
  obtain ⟨Y,h⟩ := (upper_minimum hR hm hf hf1 x).1
  rw [← h]
  exact add_nonneg real_inner_self_nonneg (mul_nonneg hf.le (hm.2 Y))

theorem upper_pd (hR : pd R) (hm : pd M) (hf : 0 < f) (hf1 : f < 1) :
    pd (upper R f M) := by
  refine ⟨upper_selfAdj hR (pd_psd hm) hf hf1,fun x hx => ?_⟩
  obtain ⟨Y,h⟩ := (upper_minimum hR (pd_psd hm) hf hf1 x).1
  rw [← h]
  by_cases hY : Y = 0
  · have hr : R x ≠ 0 := fun he => hx (pd_injective hR (he.trans (map_zero R).symm))
    simpa only [hY, smul_zero, add_zero, quad_at_zero, mul_zero] using
      (real_inner_self_pos.mpr hr)
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (mul_pos hf (hm.2 Y hY))

end Milton.P8
