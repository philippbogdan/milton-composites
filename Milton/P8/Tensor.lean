import Milton.Defs.P8
import Mathlib.Tactic.Linarith

/-! Operator facts on the actual space of symmetric matrix loads. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ} {A B D : Tensor d}

theorem pd_psd (h : pd A) : psd A := by
  refine ⟨h.1, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, quad]
  · exact (h.2 x hx).le

theorem quad_nonneg (h : psd A) (x : V d) : 0 ≤ quad A x := h.2 x

theorem selfAdj_zero : selfAdj (0 : Tensor d) := by
  intro x y
  simp

theorem selfAdj_id : selfAdj (ContinuousLinearMap.id ℝ (V d)) := by
  intro x y
  rfl

theorem pd_id : pd (ContinuousLinearMap.id ℝ (V d)) :=
  ⟨selfAdj_id, fun _ hx => real_inner_self_pos.mpr hx⟩

theorem selfAdj_add (ha : selfAdj A) (hb : selfAdj B) : selfAdj (A+B) := by
  intro x y
  simp only [add_apply, inner_add_right, inner_add_left, ha x y, hb x y]

theorem selfAdj_sub (ha : selfAdj A) (hb : selfAdj B) : selfAdj (A-B) := by
  intro x y
  simp only [sub_apply, inner_sub_right, inner_sub_left, ha x y, hb x y]

theorem v_inner_smul_right (x y : V d) (a : ℝ) : ⟪x, a • y⟫_ℝ = a * ⟪x,y⟫_ℝ :=
  real_inner_smul_right x y a

theorem v_inner_smul_left (x y : V d) (a : ℝ) : ⟪a • x, y⟫_ℝ = a * ⟪x,y⟫_ℝ :=
  real_inner_smul_left x y a

theorem selfAdj_smul (a : ℝ) (ha : selfAdj A) : selfAdj (a • A) := by
  intro x y
  rw [smul_apply, smul_apply,
    v_inner_smul_right, v_inner_smul_left, ha x y]

theorem selfAdj_neg (ha : selfAdj A) : selfAdj (-A) := by
  intro x y
  rw [neg_apply, neg_apply, inner_neg_right, inner_neg_left, ha x y]

theorem quad_zero (x : V d) : quad 0 x = 0 := by simp [quad]

theorem quad_at_zero (A : Tensor d) : quad A 0 = 0 := by simp [quad]

theorem quad_id (x : V d) : quad (ContinuousLinearMap.id ℝ (V d)) x = ⟪x, x⟫_ℝ := rfl

theorem quad_add (A B : Tensor d) (x : V d) : quad (A+B) x = quad A x + quad B x := by
  simp only [quad, add_apply, inner_add_right]

theorem quad_sub (A B : Tensor d) (x : V d) : quad (A-B) x = quad A x - quad B x := by
  simp only [quad, sub_apply, inner_sub_right]

theorem quad_smul (a : ℝ) (A : Tensor d) (x : V d) : quad (a • A) x = a * quad A x := by
  simp only [quad, smul_apply, v_inner_smul_right]

theorem quad_neg (A : Tensor d) (x : V d) : quad (-A) x = -quad A x := by
  simp only [quad, neg_apply, inner_neg_right]

theorem mixed_comm (h : selfAdj A) (x y : V d) : ⟪y, A x⟫_ℝ = ⟪x, A y⟫_ℝ := by
  rw [real_inner_comm, h x y]

theorem quad_add_vec (h : selfAdj A) (x y : V d) :
    quad A (x+y) = quad A x + 2 * ⟪x, A y⟫_ℝ + quad A y := by
  simp only [quad, map_add, inner_add_left, inner_add_right]
  rw [mixed_comm h x y]
  ring

theorem quad_sub_vec (h : selfAdj A) (x y : V d) :
    quad A (x-y) = quad A x - 2 * ⟪x, A y⟫_ℝ + quad A y := by
  simp only [quad, map_sub, inner_sub_left, inner_sub_right]
  rw [mixed_comm h x y]
  ring

theorem quad_smul_vec (A : Tensor d) (a : ℝ) (x : V d) :
    quad A (a • x) = a ^ 2 * quad A x := by
  simp only [quad, map_smul, v_inner_smul_left, v_inner_smul_right]
  ring

theorem quad_line (h : selfAdj A) (x y : V d) (t : ℝ) :
    quad A (x + t • y) = quad A x + 2 * t * ⟪x, A y⟫_ℝ + t^2 * quad A y := by
  rw [quad_add_vec h, map_smul, v_inner_smul_right, quad_smul_vec]
  ring

theorem polarize (ha : selfAdj A) (x y : V d) :
    ⟪x, A y⟫_ℝ = (quad A (x+y) - quad A x - quad A y) / 2 := by
  rw [quad_add_vec ha]
  ring

theorem tensor_ext (ha : selfAdj A) (hb : selfAdj B)
    (h : ∀ x, quad A x = quad B x) : A = B := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [polarize ha, polarize hb, h, h, h]

theorem psd_zero : psd (0 : Tensor d) := by
  exact ⟨selfAdj_zero, fun x => (quad_zero x).ge⟩

theorem psd_add (ha : psd A) (hb : psd B) : psd (A+B) := by
  refine ⟨selfAdj_add ha.1 hb.1, fun x => ?_⟩
  rw [quad_add]
  exact add_nonneg (ha.2 x) (hb.2 x)

theorem psd_smul {a : ℝ} (ha : 0 ≤ a) (h : psd A) : psd (a • A) := by
  refine ⟨selfAdj_smul _ h.1, fun x => ?_⟩
  rw [quad_smul]
  exact mul_nonneg ha (h.2 x)

theorem pd_smul {a : ℝ} (ha : 0 < a) (h : pd A) : pd (a • A) := by
  refine ⟨selfAdj_smul _ h.1, fun x hx => ?_⟩
  rw [quad_smul]
  exact mul_pos ha (h.2 x hx)

theorem psd_add_pd (ha : psd A) (hb : pd B) : pd (A+B) := by
  refine ⟨selfAdj_add ha.1 hb.1, fun x hx => ?_⟩
  rw [quad_add]
  exact add_pos_of_nonneg_of_pos (ha.2 x) (hb.2 x hx)

theorem psd_sub_iff (ha : selfAdj A) (hb : selfAdj B) :
    psd (A-B) ↔ ∀ x, quad B x ≤ quad A x := by
  simp only [psd, selfAdj_sub ha hb, true_and, quad_sub, sub_nonneg]

theorem pd_injective (ha : pd A) : Function.Injective A := by
  apply (injective_iff_map_eq_zero A).mpr
  intro x hx
  by_contra hne
  have h := ha.2 x hne
  simp [quad, hx] at h

theorem pd_bijective (ha : pd A) : Function.Bijective A :=
  ⟨pd_injective ha, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp
    (pd_injective ha)⟩

theorem inverse_apply (ha : pd A) (x : V d) : A.inverse (A x) = x := by
  let e := (LinearEquiv.ofBijective A.toLinearMap (pd_bijective ha)).toContinuousLinearEquiv
  change e.toContinuousLinearMap.inverse (e x) = x
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

theorem apply_inverse (ha : pd A) (x : V d) : A (A.inverse x) = x := by
  obtain ⟨y, rfl⟩ := (pd_bijective ha).2 x
  rw [inverse_apply ha]

theorem inverse_pd (ha : pd A) : pd A.inverse := by
  constructor
  · intro x y
    obtain ⟨u, rfl⟩ := (pd_bijective ha).2 x
    obtain ⟨v, rfl⟩ := (pd_bijective ha).2 y
    rw [inverse_apply ha, inverse_apply ha, ha.1 u v]
  · intro x hx
    obtain ⟨u, rfl⟩ := (pd_bijective ha).2 x
    have hu : u ≠ 0 := by rintro rfl; simp at hx
    unfold quad
    rw [inverse_apply ha, real_inner_comm]
    exact ha.2 u hu

theorem inverse_inverse (ha : pd A) : A.inverse.inverse = A := by
  apply ContinuousLinearMap.ext
  intro x
  exact (pd_injective (inverse_pd ha)) (by rw [apply_inverse (inverse_pd ha), inverse_apply ha])

theorem material_pd (p : Phase) (h : pd D) : pd (material p D) := by
  cases p
  · exact h
  · exact inverse_pd h

theorem quad_eq_zero_iff (h : psd A) (x : V d) : quad A x = 0 ↔ A x = 0 := by
  constructor
  · intro hzero
    apply ext_inner_left ℝ
    intro y
    rw [inner_zero_right]
    by_contra hne
    let t := -(quad A y + 1) / (2 * ⟪y, A x⟫_ℝ)
    have ht : t * (2 * ⟪y, A x⟫_ℝ) = -(quad A y + 1) :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hne)
    have hq := h.2 (y + t • x)
    rw [quad_line h.1, hzero, mul_zero] at hq
    linarith
  · intro hz
    simp [quad, hz]

end Milton.P8
