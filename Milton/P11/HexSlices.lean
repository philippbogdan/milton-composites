import Milton.P11.Hex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-!
Slices of the physical hexagon. Scaling the vertical coordinate by √3
gives a region with rational vertices and area six.
-/
noncomputable section
namespace Milton.P11
open MeasureTheory Set Function Milton.Elastic
open scoped Interval

theorem hex_measurable : MeasurableSet hex := by
  have h₀ : Continuous (fun z : X 2 => |z 0|) := by fun_prop
  have h₁ : Continuous (fun z : X 2 => |z 0| + |Real.sqrt 3 * z 1|) := by fun_prop
  exact (measurableSet_le h₀.measurable measurable_const).inter
    (measurableSet_le h₁.measurable measurable_const)

theorem hex_in_box : hex ⊆ Icc (fun _ => (-2 : ℝ)) (fun _ => 2) := by
  intro z hz
  have h₀ := abs_le.mp hz.1
  have h₁ : |z 1| ≤ 2 := by
    have hlen := hz.2
    rw [abs_mul, abs_of_pos sqrt3_pos] at hlen
    have h : 1 ≤ Real.sqrt 3 := by nlinarith [sqrt3_pos, sqrt3_sq]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have hv := abs_le.mp h₁
  have hu : -2 ≤ z 0 ∧ z 0 ≤ 2 := ⟨by linarith, by linarith⟩
  exact ⟨Fin.forall_fin_two.mpr ⟨hu.1, hv.1⟩, Fin.forall_fin_two.mpr ⟨hu.2, hv.2⟩⟩

theorem hex_integrable {f : X 2 → ℝ} (hf : Continuous f) :
    IntegrableOn f hex volume :=
  hf.integrableOn_Icc.mono_set hex_in_box

def scaled (f : X 2 → ℝ) (x y : ℝ) : ℝ := f ![x, y / Real.sqrt 3]

theorem scaled_cont {f : X 2 → ℝ} (hf : Continuous f) : Continuous (uncurry (scaled f)) := by
  apply hf.comp (f := fun p : ℝ × ℝ => ![p.1, p.2 / Real.sqrt 3])
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem by_slices {f : X 2 → ℝ} (hf : Integrable f volume) :
    (∫ z, f z) = ∫ x : ℝ, ∫ y : ℝ, f ![x, y] := by
  have hp := MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ)
  rw [← hp.integral_comp' f]
  exact integral_prod _ (hp.integrable_comp_of_integrable hf)

private theorem inner_slice (f : X 2 → ℝ) (x : ℝ) :
    (∫ y : ℝ, hex.indicator f ![x, y]) =
      (Icc (-1 : ℝ) 1).indicator
        (fun r => (Real.sqrt 3)⁻¹ * ∫ y in -(2 - |r|)..(2 - |r|), scaled f r y) x := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hx]
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    let w := (2 - |x|) / Real.sqrt 3
    have hw : 0 ≤ w := div_nonneg (by linarith) sqrt3_pos.le
    have he : (fun y : ℝ => hex.indicator f ![x, y]) =
        (Icc (-w) w).indicator (fun y => f ![x, y]) := by
      ext y
      have hm : ![x, y] ∈ hex ↔ y ∈ Icc (-w) w := by
        simp only [hex, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          hx', true_and, abs_mul, abs_of_pos sqrt3_pos, mem_Icc]
        rw [← abs_le, le_div_iff₀ sqrt3_pos]
        constructor <;> intro h <;> linarith
      by_cases hy : y ∈ Icc (-w) w
      · rw [indicator_of_mem (hm.mpr hy), indicator_of_mem hy]
      · rw [indicator_of_notMem (mt hm.mp hy), indicator_of_notMem hy]
    rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self hw)]
    unfold scaled
    rw [intervalIntegral.integral_comp_div (fun y => f ![x, y]) sqrt3_pos.ne',
      neg_div, smul_eq_mul, inv_mul_cancel_left₀ sqrt3_pos.ne']
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    exact indicator_of_notMem (fun hh : ![x, y] ∈ hex => hx (abs_le.mp hh.1)) _

theorem hex_slices {f : X 2 → ℝ} (hf : IntegrableOn f hex volume) :
    (∫ z in hex, f z) = (Real.sqrt 3)⁻¹ *
      ∫ x in (-1 : ℝ)..1, ∫ y in -(2 - |x|)..(2 - |x|), scaled f x y := by
  rw [← integral_indicator hex_measurable,
    by_slices ((integrable_indicator_iff hex_measurable).mpr hf)]
  simp_rw [inner_slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul]

end Milton.P11
