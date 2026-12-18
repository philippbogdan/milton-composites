import Milton.P4.Spectral
import Milton.P4.Variance

/-!
Negative area forces one eigenvalue into a quantitative half-plane.
We use the modulus of the cubic along the real ray. If all roots
lie to one side of a real point, their distance product cannot
decrease along the ray pointing away from them.
-/
noncomputable section
namespace Milton.P4

open Matrix
open scoped Matrix.Norms.Frobenius

variable {A : Mat} {δ R : ℝ}

theorem det_cpx (A : Mat) : (cpx A).det = (A.det:ℂ) := by
  simp [Matrix.det_fin_three]

theorem shift_real (A : Mat) (x : ℝ) :
    shiftDet (cpx A) x = ((x • (1:Mat) + A).det:ℂ) := by
  rw [← det_cpx, map_add, cpx_smul, map_one, shiftDet]

theorem shift_cubic (A : Mat) (x : ℝ) :
    (x • (1:Mat) + A).det = x^3 + x^2*A.trace + x*area A + A.det := by
  simp [Matrix.det_fin_three, area, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

theorem shift_re_positive {x y : ℝ} (hx : 0 < x) (hy : x < y)
    (ha : ∀ z : ℂ, shiftDet (cpx A) z = 0 → z.re ≤ x) :
    0 < (y • (1:Mat) + A).det := by
  let f : ℝ → ℝ := fun u => (y • (1:Mat) + u • A).det
  have hcont : Continuous f := by
    unfold f
    apply Continuous.matrix_det
    fun_prop
  have hzero : 0 < f 0 := by
    simp only [f, zero_smul, add_zero, Matrix.det_smul, Matrix.det_one]
    exact mul_pos (pow_pos (hx.trans hy) _) one_pos
  by_contra! hn
  have hone : f 1 ≤ 0 := by simpa only [f, one_smul] using hn
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hone,hzero.le⟩)
  have hp : 0 < u := lt_of_le_of_ne hu.1 fun e => by rw [← e] at he; exact hzero.ne' he
  have hz : shiftDet (cpx A) (y/u : ℝ) = 0 := by
    rw [shift_real, Complex.ofReal_eq_zero]
    have h₁ : (u • ((y/u) • (1:Mat) + A)).det = 0 := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hp.ne']
      exact he
    rw [Matrix.det_smul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hp.ne')
  have h := ha _ hz
  rw [Complex.ofReal_re, div_le_iff₀ hp] at h
  exact hy.not_ge (h.trans (mul_le_of_le_one_right hx.le hu.2))

theorem norm_along {z : ℂ} {x y : ℝ} (hx : z.re ≤ x) (hy : x ≤ y) :
    ‖(x:ℂ)-z‖ ≤ ‖(y:ℂ)-z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)]

theorem shift_mono {x y : ℝ} (hx : 0 < x) (hy : x < y)
    (ha : ∀ z : ℂ, shiftDet (cpx A) z = 0 → z.re ≤ x) :
    (x • (1:Mat) + A).det ≤ (y • (1:Mat) + A).det := by
  obtain ⟨v,hv⟩ := shift_factors (cpx A)
  have hprod : ‖shiftDet (cpx A) x‖ ≤ ‖shiftDet (cpx A) y‖ := by
    rw [hv, hv, one_mul, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun j _ => norm_along (ha _ (factor_zero hv j)) hy.le
  rw [shift_real, shift_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (shift_re_positive hx hy ha)] at hprod
  exact (le_abs_self _).trans hprod

theorem shift_reverse (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R)
    (hn : ‖A‖ ≤ 2*R) (ha : area A ≤ -δ*R^2) :
    ∃ z : ℂ, shiftDet (cpx A) z = 0 ∧ δ*R/64 < z.re := by
  by_contra! h
  let x := δ*R/64
  have hx : 0 < x := by unfold x; positivity
  have hy : x ≤ R/64 := by unfold x; nlinarith
  have hw : A.trace ≤ 6*R := by
    have hv := trace_le A
    rw [Real.norm_eq_abs] at hv
    linarith [le_abs_self A.trace]
  have ha' : area A ≤ -64*x*R := by unfold x; linarith
  have he : 7*x^2 + 3*x*A.trace + area A < 0 := by
    linarith only [ha', mul_le_mul_of_nonneg_left hw hx.le,
      mul_le_mul_of_nonneg_left hy hx.le, mul_pos hx hR]
  have hm := shift_mono (y := 2*x) hx (by linarith) h
  rw [shift_cubic, shift_cubic] at hm
  linarith only [hm, mul_neg_of_pos_of_neg hx he]

theorem shift_probe {B : CMat} {z : ℂ} (h : shiftDet B z = 0) :
    ∃ w : CMat, ‖w‖ = 1 ∧ B*w = (-z) • w := by
  obtain ⟨w,hw,he⟩ := probe_exists _ h
  rw [add_mul, Matrix.smul_mul, one_mul, add_eq_zero_iff_neg_eq] at he
  exact ⟨w,hw,by rw [neg_smul]; exact he.symm⟩

theorem shift_norm {z : ℂ} (h : shiftDet (cpx A) z = 0) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨w,hw,he⟩ := shift_probe h
  have hn := Matrix.frobenius_norm_mul (cpx A) w
  rw [he, norm_smul, norm_neg, hw, mul_one, norm_cpx, mul_one] at hn
  exact hn

end Milton.P4
