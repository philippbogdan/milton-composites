import Milton.P11.Moments
import Mathlib.Tactic.FunProp

/-! The corrected curvature has the same moments as the old one and
vanishes wherever the mask does. Its change is small in L¹. -/
noncomputable section
namespace Milton.P11.Profile
open MeasureTheory
open scoped ContDiff

variable {a b δ : ℝ} {p f : ℝ → ℝ}

def changeCurv (a b : ℝ) (p f : ℝ → ℝ) (c d t : ℝ) :=
  p t * f t - f t + p t * c + (p t * u a b t) * d

theorem smooth_change (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f) (a b c d : ℝ) :
    ContDiff ℝ ∞ (changeCurv a b p f c d) := by
  unfold changeCurv
  have h := smooth_u a b
  fun_prop

private theorem zeroth (hp : Continuous p) (hf : Continuous f) (a b c d : ℝ) :
    (∫ t in a..b, changeCurv a b p f c d t) =
      (∫ t in a..b, p t * f t) - (∫ t in a..b, f t) +
      (∫ t in a..b, p t)*c + (∫ t in a..b, p t*u a b t)*d := by
  have hu := (smooth_u a b).continuous
  unfold changeCurv
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem first (hp : Continuous p) (hf : Continuous f) (a b c d : ℝ) :
    (∫ t in a..b, u a b t * changeCurv a b p f c d t) =
      (∫ t in a..b, p t * (u a b t * f t)) - (∫ t in a..b, u a b t * f t) +
      (∫ t in a..b, p t*u a b t)*c + (∫ t in a..b, p t*(u a b t)^2)*d := by
  have hu := (smooth_u a b).continuous
  have e : (fun t => u a b t * changeCurv a b p f c d t) =
      fun t => p t * (u a b t * f t) - u a b t * f t + p t*u a b t*c +
        p t*(u a b t)^2*d := by
    funext t
    unfold changeCurv
    ring
  rw [e,intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem first_raw {D : ℝ → ℝ} (h : a < b) (hd : Continuous D)
    (h₀ : (∫ t in a..b, D t) = 0) (h₁ : (∫ t in a..b, u a b t * D t) = 0) :
    (∫ t in a..b, t * D t) = 0 := by
  have hu := (smooth_u a b).continuous
  have e : (fun t => t * D t) =
      fun t => a * D t + (b-a) * (u a b t * D t) := by
    funext t
    have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'
    unfold u
    rw [← mul_assoc, mul_div_cancel₀ _ hba]
    ring
  rw [e,intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h₀,h₁]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem restore (h : a < b) (hδ : 0 < δ) (hsmall : δ ≤ (b-a)/1000)
    (hp : ContDiff ℝ ∞ p) (hpr : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hpo : ∀ t, t ∉ Set.Ioo a b → p t = 0)
    (hm : (∫ t in a..b, 1 - p t) ≤ δ)
    (hf : ContDiff ℝ ∞ f) (hfo : ∀ t, t ∉ Set.Ioo a b → f t = 0)
    (hfr : ∀ t, |f t| ≤ 1) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧
      (∀ t, t ∉ Set.Ioo a b → D t = 0) ∧
      (∀ t, |f t + D t| ≤ 2) ∧
      (∀ t, p t = 0 → f t + D t = 0) ∧
      (∫ t in a..b, D t) = 0 ∧ (∫ t in a..b, t * D t) = 0 ∧
      (∫ t in a..b, |D t|) ≤ 201*δ := by
  have hu := (smooth_u a b).continuous
  have hua (t : ℝ) (ht : t ∈ Set.Icc a b) : |u a b t| ≤ 1 :=
    (abs_of_nonneg (u_mem h ht).1).le.trans (u_mem h ht).2
  have hA := lost h hp.continuous hpr hm (continuous_const (y := (1:ℝ))) (by simp)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hA
  have hB := lost h hp.continuous hpr hm hu hua
  rw [u_integral h] at hB
  have hu2 : Continuous (fun t => (u a b t)^2) := hu.pow 2
  have hC := lost h hp.continuous hpr hm hu2 (by
    intro t ht
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hua t ht))
  rw [u_sq_integral h] at hC
  have hx := lost h hp.continuous hpr hm hf.continuous (fun t _ => hfr t)
  have huf : Continuous (fun t => u a b t * f t) := hu.mul hf.continuous
  have hy := lost h hp.continuous hpr hm huf (by
    intro t ht
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hua t ht)).trans (hfr t))
  have hba := sub_pos.mpr h
  obtain ⟨c,d,h₀,h₁,hbound⟩ := coefficients hba hδ.le hsmall hA hB hC hx hy
  let D := changeCurv a b p f c d
  have hd : ContDiff ℝ ∞ D := smooth_change hp hf a b c d
  have hi₀ : (∫ t in a..b, D t) = 0 := by
    rw [zeroth hp.continuous hf.continuous]
    linarith only [h₀]
  have hi₁ : (∫ t in a..b, u a b t * D t) = 0 := by
    rw [first hp.continuous hf.continuous]
    linarith only [h₁]
  have hb (t : ℝ) (ht : t ∈ Set.Icc a b) :
      |p t*c + p t*u a b t*d| ≤ 200*δ/(b-a) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hpr t).1]
    refine le_trans (add_le_add ?_ ?_) hbound
    · exact mul_le_of_le_one_left (abs_nonneg _) (hpr t).2
    · exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) (hpr t).2).trans (hua t ht))
  have hzero (t : ℝ) (ht : p t = 0) : f t + D t = 0 := by
    simp [D, changeCurv, ht]
  refine ⟨D,hd,?_,?_,hzero,hi₀,first_raw h hd.continuous hi₀ hi₁,?_⟩
  · intro t ht
    simp [D,changeCurv,hpo t ht,hfo t ht]
  · intro t
    by_cases ht : t ∈ Set.Ioo a b
    · have hu' := hb t (Set.Ioo_subset_Icc_self ht)
      have hs : 200*δ/(b-a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      rw [show f t + D t = p t * f t + (p t*c + p t*u a b t*d) by
        unfold D changeCurv; ring]
      apply (abs_add_le _ _).trans
      have hp' : |p t * f t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hpr t).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hpr t).2).trans (hfr t)
      linarith only [hp',hu',hs]
    · rw [hzero t (hpo t ht)]
      norm_num
  · have hpt (t : ℝ) (ht : t ∈ Set.Icc a b) :
        |D t| ≤ (1 - p t) + 200*δ/(b-a) := by
      rw [show D t = -(1-p t)*f t + (p t*c + p t*u a b t*d) by
        unfold D changeCurv; ring]
      apply (abs_add_le _ _).trans
      apply add_le_add _ (hb t ht)
      have hn := sub_nonneg.mpr (hpr t).2
      rw [abs_mul, abs_neg, abs_of_nonneg hn]
      exact mul_le_of_le_one_right hn (hfr t)
    have hpm : Continuous (fun t => (1 - p t) + 200*δ/(b-a)) :=
      (continuous_const.sub hp.continuous).add continuous_const
    apply (intervalIntegral.integral_mono_on h.le (hd.continuous.abs.intervalIntegrable _ _)
      (hpm.intervalIntegrable _ _) hpt).trans
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
      smul_eq_mul, mul_div_cancel₀ _ hba.ne']
    · linarith only [hm]
    all_goals apply Continuous.intervalIntegrable; have := hp.continuous; fun_prop

end Milton.P11.Profile
