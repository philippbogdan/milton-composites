import Milton.P4.Matrix
import Milton.P4.Coordinates
import Milton.Common.SmoothCutoff

/-!
A slow cutoff in the doubled box. Average a cutoff and a much smaller
rescaled copy. At each point at least one copy is locally constant. Thus
each averaging step halves both weighted derivative bounds.
-/

noncomputable section
namespace Milton.P4.Patch
open Set Filter Topology Potential
open scoped Matrix.Norms.Frobenius

variable {f g : Vec → ℝ} {x : Vec}

theorem hess_congr (h : f =ᶠ[𝓝 x] g) : hess f x = hess g x := by
  ext i j
  have he : (fun y => fderiv ℝ f y (Pi.single j 1)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (Pi.single j 1)) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (Pi.single i 1)) he.fderiv_eq

theorem hess_flat {c : ℝ} (h : f =ᶠ[𝓝 x] (fun _ => c)) :
    fderiv ℝ f x = 0 ∧ hess f x = 0 := by
  rw [h.fderiv_eq, hess_congr h, fderiv_const_apply]
  refine ⟨rfl, ?_⟩
  ext i j
  simp [hess]

private theorem diff_partial (h : ContDiff ℝ 2 f) (j : Fin 3) :
    Differentiable ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact (hc.clm_apply contDiff_const).differentiable one_ne_zero

theorem hess_const_mul (a : ℝ) (hf : ContDiff ℝ 2 f) (x : Vec) :
    hess (fun y => a * f y) x = a • hess f x := by
  ext i j
  have hd := hf.differentiable (by norm_num)
  simp only [hess, Matrix.of_apply, fderiv_const_mul (hd _) a,
    smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [fderiv_const_mul (diff_partial hf j x)]
  rfl

theorem hess_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Vec) :
    hess (fun y => f y + g y) x = hess f x + hess g x := by
  ext i j
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  simp only [hess, Matrix.of_apply, fderiv_fun_add (hd _) (he _),
    add_apply, Matrix.add_apply]
  rw [fderiv_fun_add (diff_partial hf j x) (diff_partial hg j x)]
  rfl

private theorem deriv_dilate (c : ℝ) (hf : Differentiable ℝ f) (x : Vec) :
    fderiv ℝ (fun y : Vec => f (c • y)) x = c • fderiv ℝ f (c • x) := by
  have he : DifferentiableAt ℝ (fun y : Vec => c • y) x :=
    (differentiableAt_id (𝕜 := ℝ) (x := x)).const_smul c
  change fderiv ℝ (f ∘ (fun y : Vec => c • y)) x = _
  rw [fderiv_comp x (hf _) he, fderiv_fun_const_smul (show DifferentiableAt ℝ (fun y => y) x from differentiableAt_id) c,
    fderiv_fun_id, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

theorem hess_dilate (c : ℝ) (hf : ContDiff ℝ 2 f) (x : Vec) :
    hess (fun y : Vec => f (c • y)) x = c^2 • hess f (c • x) := by
  ext i j
  have hd := hf.differentiable (by norm_num)
  have he : Differentiable ℝ (fun y : Vec => fderiv ℝ f (c • y) (Pi.single j 1)) :=
    (diff_partial hf j).comp (differentiable_id.const_smul c)
  simp only [hess, Matrix.of_apply, deriv_dilate c hd, smul_apply,
    smul_eq_mul, Matrix.smul_apply]
  rw [fderiv_const_mul (he x), deriv_dilate c (diff_partial hf j)]
  simp only [smul_apply, smul_eq_mul, pow_two, mul_assoc]

private def Slow (R B : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ η : Vec → ℝ, ContDiff ℝ 2 η ∧
    (∀ x, η x ∈ Icc (0:ℝ) 1) ∧ (∀ x, ‖x‖ ≤ r → η x = 1) ∧
    (∀ x, R ≤ ‖x‖ → η x = 0) ∧ (∀ x, ‖x‖ * ‖fderiv ℝ η x‖ ≤ B) ∧
    (∀ x, ‖x‖^2 * ‖hess η x‖ ≤ B)

private theorem slow_start {R : ℝ} (hR : 0 < R) : ∃ B > 0, Slow R B := by
  obtain ⟨η,hη,_,ht,hi,ho⟩ := Milton.smooth_cutoff (isCompact_closedBall (0:Vec) (R/2))
    Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self hR))
  have hf : ContDiff ℝ 2 η := hη.of_le (by simp)
  have he (x : Vec) (h : R ≤ ‖x‖) : η =ᶠ[𝓝 x] (fun _ => 0) := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hx
    have : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using ht hx
    exact h.not_gt this
  have hd : Continuous (fun x => ‖x‖ * ‖fderiv ℝ η x‖) :=
    continuous_norm.mul (hf.continuous_fderiv (by norm_num)).norm
  have hs : Continuous (fun x => ‖x‖ ^ 2 * ‖hess η x‖) :=
    (continuous_norm.pow 2).mul (hess_continuous hf).norm
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Vec) R).exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Vec) R).exists_bound_of_continuousOn hs.continuousOn
  have hp : 0 < max 1 (max A B) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨_,hp,R/2,half_pos hR,half_lt_self hR,η,hf,hi,?_,fun x hx => (he x hx).eq_of_nhds,?_,?_⟩
  · exact fun x hx => (ho x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).eq_of_nhds
  · intro x
    rcases le_total R ‖x‖ with h|h
    · rw [(hess_flat (he x h)).1, norm_zero, mul_zero]
      exact hp.le
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact (hA x (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)).trans
      ((le_max_left A B).trans (le_max_right ..))
  · intro x
    rcases le_total R ‖x‖ with h|h
    · rw [(hess_flat (he x h)).2, norm_zero, mul_zero]
      exact hp.le
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact (hB x (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)).trans
      ((le_max_right A B).trans (le_max_right ..))

private theorem half_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (w B : ℝ) (hu : w * ‖u‖ ≤ B) (hv : w * ‖v‖ ≤ B)
    (hz : u = 0 ∨ v = 0) : w * ‖(1/2:ℝ) • (u+v)‖ ≤ B/2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  rcases hz with rfl|rfl
  · rw [zero_add]
    linarith
  · rw [add_zero]
    linarith

private theorem slow_half {R B : ℝ} (h : Slow R B) : Slow R (B/2) := by
  obtain ⟨r,hr,hR,η,hη,hi,ho,hz,hd,hs⟩ := h
  let c := 2*R/r
  have hc : 1 < c := (lt_div_iff₀ hr).mpr (by linarith only [hr,hR])
  have hc' : 0 < c := lt_trans zero_lt_one hc
  have hr' : r/c ≤ r := div_le_self hr.le hc.le
  have hrR : R < c * r := by
    rw [show c * r = 2 * R from div_mul_cancel₀ _ hr.ne']
    linarith only [hr,hR]
  let θ : Vec → ℝ := fun y => η (c • y)
  have hθ : ContDiff ℝ 2 θ := hη.comp (contDiff_id.const_smul c)
  have he (x : Vec) : ‖c • x‖ = c * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc']
  have flat (x : Vec) : (fderiv ℝ η x = 0 ∧ hess η x = 0) ∨
      (fderiv ℝ θ x = 0 ∧ hess θ x = 0) := by
    by_cases h : ‖x‖ < r
    · left
      apply hess_flat (c := 1)
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact ho y (le_of_lt hy)
    · right
      apply hess_flat (c := 0)
      have hh : R < ‖c • x‖ := by
        rw [he]
        exact hrR.trans_le (mul_le_mul_of_nonneg_left (le_of_not_gt h) hc'.le)
      have hscale : Continuous (fun x : Vec => c • x) := continuous_id.const_smul c
      have hcont : Continuous (fun x : Vec => ‖c • x‖) := hscale.norm
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hh)] with y hy
      exact hz _ (le_of_lt hy)
  have hη' := hη.differentiable (by norm_num)
  have hθ' := hθ.differentiable (by norm_num)
  refine ⟨r/c, div_pos hr hc', hr'.trans_lt hR, fun x => (1/2)*(η x + θ x),
    contDiff_const.mul (hη.add hθ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨ha,hb⟩ := hi x
    obtain ⟨ha',hb'⟩ := hi (c • x)
    unfold θ
    constructor <;> linarith only [ha,hb,ha',hb']
  · intro x hx
    have : ‖c • x‖ ≤ r := by
      rw [he, mul_comm]
      exact (le_div_iff₀ hc').mp hx
    show (1/2) * (η x + η (c • x)) = 1
    rw [ho x (hx.trans hr'), ho _ this]
    norm_num
  · intro x hx
    have : R ≤ ‖c • x‖ := by
      rw [he]
      exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) hc.le)
    show (1/2) * (η x + η (c • x)) = 0
    rw [hz x hx, hz _ this, add_zero, mul_zero]
  · intro x
    have hadd : DifferentiableAt ℝ (fun y => η y + θ y) x := (hη' x).add (hθ' x)
    rw [fderiv_const_mul hadd, fderiv_fun_add (hη' x) (hθ' x)]
    apply half_bound _ _ _ _ (hd x) _ ((flat x).imp And.left And.left)
    unfold θ
    rw [deriv_dilate c hη', norm_smul, Real.norm_eq_abs, abs_of_pos hc',
      ← mul_assoc, mul_comm _ c, ← he]
    exact hd _
  · intro x
    rw [hess_const_mul _ (hη.add hθ), hess_add hη hθ]
    apply half_bound _ _ _ _ (hs x) _ ((flat x).imp And.right And.right)
    unfold θ
    rw [hess_dilate c hη, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c),
      ← mul_assoc, ← mul_pow, mul_comm _ c, ← he]
    exact hs _

/-- The gradient and Hessian can be made small after scaling each by
the corresponding power of the distance from the center. -/
theorem slow_cutoff {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ η : Vec → ℝ, ContDiff ℝ 2 η ∧
      (∀ x, η x ∈ Icc (0:ℝ) 1) ∧ (∀ x, ‖x‖ ≤ r → η x = 1) ∧
      (∀ x, R ≤ ‖x‖ → η x = 0) ∧ (∀ x, ‖x‖ * ‖fderiv ℝ η x‖ ≤ ε) ∧
      (∀ x, ‖x‖^2 * ‖Potential.hess η x‖ ≤ ε) := by
  obtain ⟨B,hB,hη⟩ := slow_start hR
  have hall (n : ℕ) : Slow R ((1/2:ℝ)^n * B) := by
    induction n with
    | zero => simpa using hη
    | succ n ih =>
      rw [pow_succ, show (1/2:ℝ)^n * (1/2) * B = ((1/2:ℝ)^n * B)/2 by ring]
      exact slow_half ih
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hB) (by norm_num : (1/2:ℝ) < 1)
  have hlt := (lt_div_iff₀ hB).mp hn
  obtain ⟨r,hr,hrR,η,hη,hi,ho,hz,hd,hs⟩ := hall n
  exact ⟨r,hr,hrR,η,hη,hi,ho,hz,fun x => (hd x).trans hlt.le,fun x => (hs x).trans hlt.le⟩

end Milton.P4.Patch
