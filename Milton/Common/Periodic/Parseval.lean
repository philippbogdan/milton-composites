import Milton.Common.Periodic.Measure
import Milton.Common.Periodic.Wave
import Mathlib.Tactic.Ring

/-! Real Fourier coefficients on any normalized physical period. -/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set UnitAddTorus
attribute [local instance] instMeasureSpaceUnitAddCircle

variable {d : ℕ}

theorem mFourier_reducePeriod (L : Lattice d) (k : Fin d → ℤ) (x : X d) :
    mFourier k (reducePeriod L x) = Complex.exp ((wave L k x : ℂ) * Complex.I) := by
  change ∏ i, fourier (k i) (L.symm x i : UnitAddCircle) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
  congr 1
  unfold wave
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mFourier_representative (L : Lattice d) (k : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    mFourier k x = Complex.exp ((wave L k (representative L x) : ℂ) * Complex.I) := by
  simpa only [reducePeriod_representative] using mFourier_reducePeriod L k (representative L x)

local instance circle_mass : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1))
  infer_instance

theorem periodicParseval (L : Lattice d) {u : X d → ℝ} (h : MemLp u 2 (periodMeasure L)) :
    HasSum (fun k : Fin d → ℤ =>
      (∫ x, u x * Real.cos (wave L k x) ∂periodMeasure L)^2 +
      (∫ x, u x * Real.sin (wave L k x) ∂periodMeasure L)^2)
    (∫ x, (u x)^2 ∂periodMeasure L) := by
  let f : UnitAddTorus (Fin d) → ℂ := fun t => ↑(u (representative L t))
  have hf : MemLp f 2 volume :=
    (h.comp_measurePreserving (representative_measurePreserving L)).ofReal
  have hsum := hasSum_sq_mFourierCoeff (hf.toLp f)
  have hEq : (∫ t, ‖hf.toLp f t‖^2) = ∫ x, (u x)^2 ∂periodMeasure L := by
    rw [← integral_representative L]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    simp [ht, f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hEq] at hsum
  apply hsum.congr_fun
  intro k
  have he : mFourierCoeff (hf.toLp f) k = ∫ t, (mFourier (-k) t) * f t := by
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
    ← Complex.reCLM.integral_comp_comm hi, ← Complex.imCLM.integral_comp_comm hi,
    ← integral_representative L, ← integral_representative L]
  simp only [f, Complex.reCLM_apply, Complex.imCLM_apply, mFourier_neg, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero, zero_add, neg_mul, integral_neg, neg_sq]
  congr 2
  · apply integral_congr_ae
    filter_upwards with t
    rw [mFourier_representative L, Complex.exp_ofReal_mul_I_re, mul_comm]
  · apply integral_congr_ae
    filter_upwards with t
    rw [mFourier_representative L, Complex.exp_ofReal_mul_I_im, mul_comm]

end Milton.Elastic
