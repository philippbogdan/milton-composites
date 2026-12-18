import Milton.P11.HexSlices
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact complementary energy for the two polynomial patches in the hexagon. -/
noncomputable section
namespace Milton.P11
open MeasureTheory Set Function Milton.Elastic

private def poly (a b c d e f x : ℝ) :=
  a * x^5 + b * x^4 + c * x^3 + d * x^2 + e * x^1 + f * x^0

private theorem poly_int (a b c d e f s t : ℝ) :
    (∫ x in s..t, poly a b c d e f x) =
    a * ((t^6 - s^6)/6) + b * ((t^5 - s^5)/5) +
    c * ((t^4 - s^4)/4) + d * ((t^3 - s^3)/3) +
    e * ((t^2 - s^2)/2) + f * (t - s) := by
  unfold poly
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private def patchA (x y : ℝ) := (9/8) * (2 - x^2 + y^2)^2
private def patchB (x y : ℝ) :=
  (9/32) * (4 + x^2 - 2*x*y - y^2)^2 + (27/8)*x^4

private theorem patchA_int (x : ℝ) :
    (∫ y in 0..x, patchA x y) = 3*x^5/5 - 3*x^3 + 9*x/2 := by
  have h : patchA x = poly 0 (9/8) 0 (9/2 - 9*x^2/4) 0
      (9*x^4/8 - 9*x^2/2 + 9/2) := by
    ext y
    unfold patchA poly
    ring
  rw [h, poly_int]
  ring

private theorem patchB_int (x : ℝ) :
    (∫ y in x..(2 - x), patchB x y) =
      -39*x^5/5 + 9*x^4 - 3*x^3 + 6*x^2 - 9*x + 24/5 := by
  have h : patchB x = poly 0 (9/32) (9*x/8) (9*x^2/16 - 9/4) (-9*x^3/8 - 9*x/2)
      (117*x^4/32 + 9*x^2/4 + 9/2) := by
    ext y
    unfold patchB poly
    ring
  rw [h, poly_int]
  ring

private def piece (x y : ℝ) := if y ≤ x then patchA x y else patchB x y

private theorem piece_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (x y : α → ℝ) (hx : Measurable x) (hy : Measurable y)
    (hA : Integrable (fun z => patchA (x z) (y z)) μ)
    (hB : Integrable (fun z => patchB (x z) (y z)) μ) :
    Integrable (fun z => piece (x z) (y z)) μ := by
  let s := {z | y z ≤ x z}
  have hs : MeasurableSet s := measurableSet_le hy hx
  refine ((hA.indicator hs).add (hB.indicator hs.compl)).congr (ae_of_all _ fun z => ?_)
  by_cases h : y z ≤ x z <;> simp [s, piece, h]

theorem ideal_integrable : IntegrableOn idealCost hex volume := by
  refine piece_integrable (μ := volume.restrict hex) (fun z : X 2 => |z 0|) (fun z => |Real.sqrt 3 * z 1|)
    (by fun_prop) (by fun_prop) ?_ ?_
  · apply hex_integrable
    unfold patchA
    fun_prop
  · apply hex_integrable
    unfold patchB
    fun_prop

private theorem slice_integrable (x a b : ℝ) :
    IntervalIntegrable (fun y => piece x |y|) volume a b := by
  have h (s t : ℝ) : IntegrableOn (fun y => piece x |y|) (Ioc s t) volume := by
    refine piece_integrable (fun _ => x) (fun y : ℝ => |y|) measurable_const
      (by fun_prop) ?_ ?_
    · apply Continuous.integrableOn_Ioc
      unfold patchA
      fun_prop
    · apply Continuous.integrableOn_Ioc
      unfold patchB
      fun_prop
  exact ⟨h a b, h b a⟩

private theorem even_int (g : ℝ → ℝ) (h : ∀ x, g (-x) = g x)
    (hi : ∀ a b, IntervalIntegrable g volume a b) (t : ℝ) :
    (∫ x in -t..t, g x) = 2 * ∫ x in 0..t, g x := by
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := t) g
  simp_rw [h, neg_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-t) 0) (hi 0 t), ← hn]
  ring

private def slicePoly := poly (-36/5) 9 (-6) 6 (-9/2) (24/5)

private theorem scaled_ideal (x y : ℝ) : scaled idealCost x y = piece |x| |y| := by
  change piece |x| |Real.sqrt 3 * (y / Real.sqrt 3)| = _
  have := sqrt3_pos
  rw [show Real.sqrt 3 * (y / Real.sqrt 3) = y by field_simp]

private theorem slice_int {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in -(2 - x)..(2 - x), piece x |y|) = 2 * slicePoly x := by
  have h : x ≤ 2 - x := by linarith [hx.2]
  have hA : (∫ y in 0..x, piece x |y|) = ∫ y in 0..x, patchA x y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro y hy
    simp only [piece, abs_of_nonneg hy.1, ite_eq_left hy.2]
  have hB : (∫ y in x..(2-x), piece x |y|) = ∫ y in x..(2-x), patchB x y := by
    apply intervalIntegral.integral_congr_ae
    apply ae_of_all
    intro y hy
    rw [uIoc_of_le h] at hy
    simp only [piece, abs_of_nonneg (hx.1.trans hy.1.le), ite_eq_right (not_le.mpr hy.1)]
  rw [even_int (fun y => piece x |y|) (by simp) (slice_integrable x),
      ← intervalIntegral.integral_add_adjacent_intervals (slice_integrable x 0 x)
        (slice_integrable x x (2 - x)), hA, hB, patchA_int, patchB_int]
  unfold slicePoly poly
  ring

private theorem outer_int : (∫ x in (-1 : ℝ)..1, 2 * slicePoly |x|) = 4 * (73 / 20) := by
  have h : Continuous (fun x => 2 * slicePoly |x|) := by
    unfold slicePoly poly
    fun_prop
  rw [even_int _ (by simp) (h.intervalIntegrable (μ := volume))]
  have he : (∫ x in (0:ℝ)..1, 2 * slicePoly |x|) =
      ∫ x in (0:ℝ)..1, 2 * slicePoly x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [abs_of_nonneg hx.1]
  rw [he, intervalIntegral.integral_const_mul, slicePoly, poly_int]
  norm_num

theorem ideal_integral : (∫ z in hex, idealCost z) = 2 * Real.sqrt 3 * (73 / 30) := by
  have h : (∫ x in (-1:ℝ)..1, ∫ y in -(2 - |x|)..(2 - |x|), scaled idealCost x y) =
      ∫ x in (-1:ℝ)..1, 2 * slicePoly |x| := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    intro x hx
    simp_rw [scaled_ideal]
    exact slice_int ⟨abs_nonneg x, abs_le.mpr hx⟩
  rw [hex_slices ideal_integrable, h, outer_int]
  have := sqrt3_pos
  field_simp
  nlinarith only [sqrt3_sq]

end Milton.P11
