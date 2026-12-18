import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth second primitive with compact support and controlled
first derivative when both integral moments of its input vanish. -/
noncomputable section
namespace Milton.P11.Profile

open MeasureTheory Filter
open scoped ContDiff

variable {a b δ : ℝ} {D : ℝ → ℝ}

def prim (a : ℝ) (D : ℝ → ℝ) (t : ℝ) := ∫ s in a..t, D s

def twice (a : ℝ) (D : ℝ → ℝ) (t : ℝ) :=
  t * prim a D t - prim a (fun s => s * D s) t

theorem prim_hasDerivAt (a : ℝ) (h : Continuous D) (t : ℝ) :
    HasDerivAt (prim a D) (D t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem deriv_prim (a : ℝ) (h : Continuous D) : deriv (prim a D) = D :=
  funext fun t => (prim_hasDerivAt a h t).deriv

theorem smooth_prim (a : ℝ) (h : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (prim a D) := by
  rw [contDiff_infty_iff_deriv, deriv_prim a h.continuous]
  exact ⟨fun t => (prim_hasDerivAt a h.continuous t).differentiableAt, h⟩

theorem smooth_twice (a : ℝ) (h : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (twice a D) :=
  (contDiff_id.mul (smooth_prim a h)).sub (smooth_prim a (contDiff_id.mul h))

theorem deriv_twice (a : ℝ) (h : Continuous D) : deriv (twice a D) = prim a D := by
  funext t
  have hh : Continuous (fun s => s * D s) := continuous_id.mul h
  have ht := ((hasDerivAt_id' t).mul (prim_hasDerivAt a h t)).sub (prim_hasDerivAt a hh t)
  have h' := ht.deriv
  simp only [one_mul, add_sub_cancel_right] at h'
  exact h'

theorem prim_zero (h : Continuous D) (hout : ∀ t, t ∉ Set.Ioo a b → D t = 0)
    (hi : (∫ t in a..b, D t) = 0) (t : ℝ) (ht : t ∉ Set.Ioo a b) :
    prim a D t = 0 := by
  unfold prim
  by_cases hta : t ≤ a
  · suffices (∫ s in a..t, D s) = ∫ _ in a..t, (0:ℝ) by simpa using this
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_ge hta]
    intro s hs
    exact hout s (fun hc => hs.2.not_gt hc.1)
  · have hbt : b ≤ t := le_of_not_gt (fun h => ht ⟨lt_of_not_ge hta,h⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable a b)
      (h.intervalIntegrable b t), hi, zero_add]
    suffices (∫ s in b..t, D s) = ∫ _ in b..t, (0:ℝ) by simpa using this
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hbt]
    intro s hs
    exact hout s (fun hc => hs.1.not_gt hc.2)

theorem twice_zero (h : Continuous D) (hout : ∀ t, t ∉ Set.Ioo a b → D t = 0)
    (hi : (∫ t in a..b, D t) = 0) (hi' : (∫ t in a..b, t * D t) = 0)
    (t : ℝ) (ht : t ∉ Set.Ioo a b) : twice a D t = 0 := by
  have hh : Continuous (fun s => s * D s) := continuous_id.mul h
  have hout' : ∀ s, s ∉ Set.Ioo a b → s * D s = 0 := fun s hs => by rw [hout s hs,mul_zero]
  rw [twice, prim_zero h hout hi t ht, prim_zero hh hout' hi' t ht, mul_zero, sub_zero]

theorem prim_bound (h : Continuous D) (hout : ∀ t, t ∉ Set.Ioo a b → D t = 0)
    (hi : (∫ t in a..b, D t) = 0) (hδ : 0 < δ)
    (hc : (∫ t in a..b, |D t|) ≤ 201*δ) (t : ℝ) : |prim a D t| ≤ 201*δ := by
  by_cases ht : t ∈ Set.Ioo a b
  · apply (intervalIntegral.abs_integral_le_integral_abs ht.1.le).trans
    apply le_trans _ hc
    exact intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2.le
      (Eventually.of_forall fun _ => abs_nonneg _) (h.abs.intervalIntegrable _ _)
  · rw [prim_zero h hout hi t ht, abs_zero]
    positivity

theorem twice_bound (hab : b-a ≤ 4) (h : ContDiff ℝ ∞ D)
    (hout : ∀ t, t ∉ Set.Ioo a b → D t = 0)
    (hi : (∫ t in a..b, D t) = 0) (hi' : (∫ t in a..b, t*D t) = 0)
    (hδ : 0 < δ) (hc : (∫ t in a..b, |D t|) ≤ 201*δ)
    (t : ℝ) : |twice a D t| ≤ 804*δ := by
  by_cases ht : t ∈ Set.Ioo a b
  · have hs := smooth_twice a h
    have he : (∫ s in a..t, prim a D s) = twice a D t := by
      have hc' := (smooth_prim a h).continuous.intervalIntegrable (μ := volume) a t
      have hx := deriv_twice a h.continuous
      rw [← hx] at hc' ⊢
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (contDiff_infty_iff_deriv.mp hs).1 x) hc',
        twice_zero h.continuous hout hi hi' a (by simp), sub_zero]
    rw [← he, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 201*δ) ?_).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      linarith only [mul_le_mul_of_nonneg_left (show t-a ≤ 4 by linarith [ht.2]) hδ.le]
    · intro x _
      rw [Real.norm_eq_abs]
      exact prim_bound h.continuous hout hi hδ hc x
  · rw [twice_zero h.continuous hout hi hi' t ht, abs_zero]
    positivity

end Milton.P11.Profile
