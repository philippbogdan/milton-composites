import Milton.P9.BarChange

/-! Separate the uniform dilation from the shear. The dilation contributes
exactly the inverse length to derivatives. A transformed divergence
therefore vanishes and the strain bound involves no skew part. -/

noncomputable section
namespace Milton.P9.Bar
open Milton.Elastic Milton.Bounds Milton.P8
open scoped Matrix ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescale (q : Bar d) (x : X d) : X d := q.r⁻¹ • (x - q.center)

theorem fderiv_rescale (q : Bar d) {f : X d → E} (hf : ContDiff ℝ ∞ f) (x v : X d) :
    fderiv ℝ (fun y => f (q.rescale y)) x v = q.r⁻¹ • fderiv ℝ f (q.rescale x) v := by
  have ht : HasFDerivAt q.rescale (q.r⁻¹ • ContinuousLinearMap.id ℝ (X d)) x :=
    ((hasFDerivAt_id x).sub_const q.center).fun_const_smul _
  have h := (hf.differentiable (by simp) (q.rescale x)).hasFDerivAt.comp x ht
  rw [show (fun y => f (q.rescale y)) = f ∘ q.rescale by rfl,
    h.fderiv,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul]

theorem act_eq_push (q : Bar d) (σ : Field d) (x : X d) :
    q.act (σ (q.coord x)) = pushStress q.forward_backward σ (q.rescale x) := by
  change q.act (σ (q.coord x)) = q.act (σ (q.basisChange.symm (q.rescale x)))
  rw [q.basisChange_symm]
  rfl

theorem act_div {σ : Field d} (hs : ContDiff ℝ ∞ σ)
    (hd : ∀ x i, divStress σ x i = 0) (q : Bar d) :
    ∀ x i, divStress (fun x => q.act (σ (q.coord x))) x i = 0 := by
  intro x i
  let τ := pushStress q.forward_backward σ
  have hτ : ContDiff ℝ ∞ τ := pushStress_smooth _ hs
  simp only [q.act_eq_push]
  change divStress (fun y => τ (q.rescale y)) x i = 0
  have hzero : divStress τ (q.rescale x) i = 0 :=
    div_pushStress q.forward_backward hs hd _ _
  rw [divStress_coeff hτ] at hzero
  have hr : ContDiff ℝ ∞ q.rescale := (contDiff_id.sub contDiff_const).const_smul _
  have h : ContDiff ℝ ∞ (fun y => τ (q.rescale y)) := hτ.comp hr
  rw [divStress_coeff h]
  simp only [q.fderiv_rescale hτ,map_smul,smul_eq_mul,← Finset.mul_sum,hzero,mul_zero]

theorem spin_eq_pull (q : Bar d) (u : X d → X d) (x : X d) :
    q.spin.symm (u (q.coord x)) = pullDisp q.backward u (q.rescale x) := by
  rw [q.spin_symm, pullDisp,mulVecCL_apply q.backward,q.backward_apply]
  rfl

theorem spin_strain (q : Bar d) {u : X d → X d} (hu : ContDiff ℝ ∞ u) (z : X d) :
    sym (jac (fun x => q.spin.symm (u (q.coord x))) (q.point z)) =
      q.r⁻¹ • pullback q.backward (sym (jac u z)) := by
  let w := pullDisp q.backward u
  have hw : ContDiff ℝ ∞ w := pullDisp_smooth _ hu
  have he : jac (fun x => w (q.rescale x)) (q.point z) =
      q.r⁻¹ • jac w (q.rescale (q.point z)) := by
    funext i j
    simp only [jac,q.fderiv_rescale hw,Pi.smul_apply]
  simp only [q.spin_eq_pull]
  rw [he,sym_smul]
  have hb : physical (mul_eq_one_comm.mp q.forward_backward) (q.rescale (q.point z)) = z :=
    (q.backward_apply _).trans (q.coord_point _)
  unfold w
  rw [jac_pullDisp (mul_eq_one_comm.mp q.forward_backward) hu, hb, sym_congrGrad]

end Milton.P9.Bar
