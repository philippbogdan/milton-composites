import Milton.Common.Periodic.Modes
import Mathlib.Tactic.Ring

/-! Real and imaginary parts of torus characters, product-to-sum and
Parseval's identity in the normalization of the signed cell problem. -/

noncomputable section
namespace Milton.Bounds

open MeasureTheory UnitAddTorus

variable {d : ℕ}

theorem mode_mul (k l : Frequency d) (b c : Bool) (x : T d) :
    mode k b x * mode l c x =
      (if b && c then (-1:ℝ) / 2 else 1 / 2) * mode (k+l) (xor b c) x +
      (if !b && c then (-1:ℝ) / 2 else 1 / 2) * mode (k-l) (xor b c) x := by
  cases b <;> cases c <;>
    simp [mode, sub_eq_add_neg, mFourier_add, mFourier_neg] <;> ring

theorem mode_integrable (k : Frequency d) (b : Bool) : Integrable (mode k b) volume :=
  (mode_continuous k b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_mode_mul_zero {k l : Frequency d} (h₁ : k + l ≠ 0) (h₂ : k - l ≠ 0)
    (b c : Bool) : (∫ x, mode k b x * mode l c x) = 0 := by
  simp_rw [mode_mul]
  rw [integral_add ((mode_integrable _ _).const_mul _) ((mode_integrable _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_mode h₁, integral_mode h₂]
  simp

theorem mode_parseval {u : T d → ℝ} (h : MemLp u 2 volume) :
    HasSum (fun k : Frequency d =>
      (∫ t, mode k false t * u t)^2 + (∫ t, mode k true t * u t)^2)
      (∫ t, (u t)^2) := by
  let f : T d → ℂ := fun t => ↑(u t)
  have hf : MemLp f 2 volume := h.ofReal
  have hsum := hasSum_sq_mFourierCoeff (hf.toLp f)
  have hEq : (∫ t, ‖hf.toLp f t‖^2) = ∫ t, (u t)^2 := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    simp [ht, f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hEq] at hsum
  apply hsum.congr_fun
  intro k
  have he : mFourierCoeff (hf.toLp f) k = ∫ t, mFourier (-k) t * f t := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    simp only [ht, smul_eq_mul]
  have hi : Integrable (fun t => mFourier (-k) t * f t) volume := by
    apply (hf.integrable (by norm_num)).bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
      (c := 1)
    filter_upwards with t
    exact ((mFourier (-k)).norm_coe_le_norm t).trans_eq mFourier_norm
  rw [he, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
    ← Complex.reCLM_apply, ← Complex.imCLM_apply,
    ← Complex.reCLM.integral_comp_comm hi, ← Complex.imCLM.integral_comp_comm hi]
  simp only [f, Complex.reCLM_apply, Complex.imCLM_apply, mFourier_neg, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero, zero_add, neg_mul, integral_neg, neg_sq]
  rfl

theorem mode_complete {u : T d → ℝ} (h : MemLp u 2 volume)
    (hz : ∀ k b, (∫ t, mode k b t * u t) = 0) :
    u =ᵐ[volume] 0 := by
  have hs := mode_parseval h
  simp only [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  have he := hs.unique hasSum_zero
  have he' : (fun t => (u t)^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h.integrable_sq).mp he
  filter_upwards [he'] with t ht
  exact sq_eq_zero_iff.mp ht

end Milton.Bounds
