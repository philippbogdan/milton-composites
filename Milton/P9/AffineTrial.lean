import Milton.P9.AffineStress

/-! Equivariance of the porous one-load trials. The same single
constant bounds both the transformed recovering stresses and the
transformed strain on their supports, uniformly in the small volume. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Milton.Bounds MeasureTheory Set
open scoped Matrix InnerProductSpace ContDiff

variable {d : ℕ} {A B : Mat d} {e : V d}

theorem trialStrain_trans (hab : A*B = 1) {w : X d → X d} (hw : ContDiff ℝ ∞ w)
    (e : V d) (x : X d) :
    trialStrain e (pullDisp B w) x =
      pullback B (trialStrain (pullback A e) w ((physical hab).symm x)) := by
  unfold trialStrain
  rw [jac_pullDisp (mul_eq_one_comm.mp hab) hw,physical_flip,sym_congrGrad,
    pull_add,← pullback_mul,hab,pullback_one]

def trialBound (A B : Mat d) (C : ℝ) : ℝ :=
  max (‖pullCLM B‖ * C) (‖pullCLM Aᵀ‖ * (C * ‖pullCLM Bᵀ‖))

theorem Trial.pull (hab : A*B = 1) {C δ : ℝ} {L : Lattice d} {K : Set (X d)}
    {w : X d → X d} (h : Trial (pullback A e) C δ L K w) (hc : 0 ≤ C) :
    Trial e (trialBound A B C) δ (L.trans (physical hab)) (physical hab '' K)
      (pullDisp B w) := by
  refine ⟨(physical hab).isOpenMap _ h.openK,?_,?_,pullDisp_smooth B h.smooth,
    ?_,?_,?_⟩
  · rw [open_trans]
    exact image_mono h.inside
  · rw [real_trans]
    exact h.large
  · exact periodic_trans (physical hab) h.per (mulVecCL Bᵀ)
  · rintro _ ⟨x,hx,rfl⟩
    rw [trialStrain_trans hab h.smooth, ContinuousLinearEquiv.symm_apply_apply, h.zero x hx, pull_zero]
  intro H hH
  obtain ⟨y,hy,hp,hm,hd,he,hb,hs⟩ :=
    h.recover (pullback Bᵀ H) ((inner_pair hab _ _).trans hH)
  refine ⟨pushStress hab y,pushStress_smooth hab hy,pushStress_periodic hab hp,?_,
    div_pushStress hab hy hd,?_,?_,?_⟩
  · rw [pushStress_mean hab (integrable_period_continuous L hy.continuous),hm,
      ← pullback_mul,transpose_inverse hab,pullback_one]
  · rintro _ ⟨x,hx,rfl⟩
    rw [pushStress_apply,he x hx,← pullback_mul,transpose_inverse hab,pullback_one]
  · intro x
    let u := (physical hab).symm x
    calc
      _ ≤ ‖pullCLM Aᵀ‖ * ‖y u‖ := pull_norm _ _
      _ ≤ ‖pullCLM Aᵀ‖ * (C * (‖pullCLM Bᵀ‖ * ‖H‖)) :=
        mul_le_mul_of_nonneg_left ((hb u).trans
          (mul_le_mul_of_nonneg_left (pull_norm _ H) hc)) (norm_nonneg (pullCLM Aᵀ))
      _ = ‖pullCLM Aᵀ‖ * (C * ‖pullCLM Bᵀ‖) * ‖H‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro x hx
    have hne : y ((physical hab).symm x) ≠ 0 := by
      intro hn
      exact hx (by rw [pushStress,hn,pull_zero])
    rw [trialStrain_trans hab h.smooth]
    exact (pull_norm _ _).trans ((mul_le_mul_of_nonneg_left (hs _ hne)
      (norm_nonneg (pullCLM B))).trans (le_max_left _ _))

theorem TrialAvailable.pull (hab : A*B = 1) (h : TrialAvailable (pullback A e)) :
    TrialAvailable e := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨trialBound A B C,le_max_of_le_left (mul_nonneg (norm_nonneg (pullCLM B)) hc),?_⟩
  intro δ hδ
  obtain ⟨L,K,w,hw⟩ := h δ hδ
  exact ⟨_,_,_,hw.pull hab hc⟩

end Milton.P9
