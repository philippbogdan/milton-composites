import Milton.P11.HexSlices
import Milton.P11.AiryEnergy

/-!
Equivalence of the physical hexagon and the triangular lattice cell.
After the vertical rescaling, pair the columns at x and x+1 for
−1 ≤ x ≤ 0. Translating their lower halves by (±1,3) fills exactly
the missing upper parts of the rectangle [−1,1] × [0,3].
-/
noncomputable section
namespace Milton.P11
open MeasureTheory Set Function Milton.Elastic

variable {f : X 2 → ℝ}

private theorem periods (hp : periodic tri f) (m n : ℤ) (x y : ℝ) :
    scaled f (x + (2 * m + n)) (y + 3 * n) = scaled f x y := by
  have he : ![x + (2 * m + n), (y + 3 * n) / Real.sqrt 3] =
      ![x, y / Real.sqrt 3] + tri (fun i => ((![m, n] : Fin 2 → ℤ) i : ℝ)) := by
    ext i
    have h := sqrt3_pos.ne'
    fin_cases i <;> simp [tri_apply]
    field_simp
    rw [sqrt3_sq]
    ring
  unfold scaled
  rw [he, hp]

private theorem lift_half (hp : periodic tri f) (x h : ℝ) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    (∫ y in -h..0, scaled f x y) = ∫ y in (3 - h)..3, scaled f (x + d) y := by
  calc
    _ = ∫ y in -h..0, scaled f (x + d) (y + 3) := by
      apply intervalIntegral.integral_congr
      intro y _
      rcases hd with rfl | rfl
      · simpa using (periods hp 0 1 x y).symm
      · convert (periods hp (-1) 1 x y).symm using 2 <;> norm_num
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, sub_eq_neg_add]

private def column (f : X 2 → ℝ) (x : ℝ) : ℝ :=
  ∫ y in -(2 - |x|)..(2 - |x|), scaled f x y

private def strip (f : X 2 → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..3, scaled f x y

private theorem scaled_cont_y (hc : Continuous f) (x : ℝ) : Continuous (scaled f x) :=
  (scaled_cont hc).comp (continuous_const.prodMk continuous_id)

private theorem column_cont (hc : Continuous f) : Continuous (column f) := by
  have h (r : ℝ → ℝ) (hr : Continuous r) :
      Continuous (fun x => ∫ y in (0 : ℝ)..r x, scaled f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (scaled_cont hc) hr
  have he : column f = fun x =>
      (∫ y in (0 : ℝ)..(2 - |x|), scaled f x y) -
      (∫ y in (0 : ℝ)..-(2 - |x|), scaled f x y) := by
    ext x
    have hi := (scaled_cont_y hc x).intervalIntegrable (μ := volume)
    unfold column
    rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [he]
  exact (h _ (by fun_prop)).sub (h _ (by fun_prop))

private theorem strip_cont (hc : Continuous f) : Continuous (strip f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (scaled_cont hc) 0 3

private theorem pair_columns (hc : Continuous f) (hp : periodic tri f)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    column f x + column f (x + 1) = strip f x + strip f (x + 1) := by
  let h := 2 - |x|
  let k := 2 - |x + 1|
  have hk : 3 - h = k := by
    dsimp [h, k]
    rw [abs_of_nonpos hx.2, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x + 1)]
    ring
  have hh : 3 - k = h := by linarith
  have h₁ := lift_half hp x h (d := 1) (Or.inl rfl)
  have h₂ := lift_half hp (x + 1) k (d := -1) (Or.inr rfl)
  rw [hk] at h₁
  rw [hh, add_neg_cancel_right] at h₂
  have hi := (scaled_cont_y hc x).intervalIntegrable (μ := volume)
  have hj := (scaled_cont_y hc (x + 1)).intervalIntegrable (μ := volume)
  unfold column strip
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-h) 0) (hi 0 h),
      ← intervalIntegral.integral_add_adjacent_intervals (hj (-k) 0) (hj 0 k),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h 3),
      ← intervalIntegral.integral_add_adjacent_intervals (hj 0 k) (hj k 3), h₁, h₂]
  ring

private theorem pair_integral {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (-1 : ℝ)..1, g x) = ∫ x in (-1 : ℝ)..0, g x + g (x + 1) := by
  have hc : Continuous (fun x => g (x + 1)) := by fun_prop
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, neg_add_cancel, zero_add,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]

private theorem hex_rectangle (hc : Continuous f) (hp : periodic tri f) :
    (∫ z in hex, f z) = (Real.sqrt 3)⁻¹ * ∫ x in (-1 : ℝ)..1, strip f x := by
  rw [hex_slices (hex_integrable hc)]
  congr 1
  change (∫ x in (-1 : ℝ)..1, column f x) = _
  rw [pair_integral (column_cont hc), pair_integral (strip_cont hc)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  exact fun _ hx => pair_columns hc hp hx

private theorem tri_integral_coords (hc : Continuous f) :
    (∫ z, f z ∂periodMeasure tri) =
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, scaled f (2 * u + v) (3 * v) := by
  have he (u v : ℝ) : scaled f (2 * u + v) (3 * v) = f (tri ![u,v]) := by
    have hs : 3 * v / Real.sqrt 3 = Real.sqrt 3 * v := by
      rw [div_eq_iff sqrt3_pos.ne']
      nlinarith only [congrArg (fun t : ℝ => t * v) sqrt3_sq]
    simp [scaled, tri_apply, hs]
  have hs : Icc (0 : X 2) (fun _ => (1 : ℝ)) = univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_pi, mem_univ, forall_const, mem_Icc, Pi.le_def, Pi.zero_apply, forall_and]
  have hi := (hc.comp tri.continuous).integrableOn_Icc (μ := volume)
    (a := (0 : X 2)) (b := fun _ => (1 : ℝ))
  rw [periodMeasure, integral_map tri.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  simp_rw [he, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  unfold IntegrableOn at hi
  rw [hs, volume_pi, Measure.restrict_pi_pi] at hi ⊢
  have h := MeasurePreserving.symm _ (measurePreserving_finTwoArrow
    (volume.restrict (Icc (0 : ℝ) 1)))
  rw [← h.integral_comp' (fun x => f (tri x))]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hi)

private theorem horizontal_mean (hp : periodic tri f) (v : ℝ) :
    (∫ u in (0 : ℝ)..1, scaled f (2 * u + v) (3 * v)) =
      (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, scaled f x (3 * v) := by
  let g := fun x => scaled f x (3 * v)
  have hper : Periodic g 2 := by
    intro x
    simpa [g] using periods hp 1 0 x (3 * v)
  change (∫ u in (0 : ℝ)..1, g (2 * u + v)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun u => g (u + v)) (by norm_num : (2:ℝ) ≠ 0),
    mul_zero, mul_one, intervalIntegral.integral_comp_add_right, smul_eq_mul,
    zero_add, add_comm (2 : ℝ) v, hper.intervalIntegral_add_eq v (-1)]
  norm_num [g]

private theorem rectangle_swap (hc : Continuous f) :
    (∫ x in (-1 : ℝ)..1, strip f x) =
      ∫ y in (0 : ℝ)..3, ∫ x in (-1 : ℝ)..1, scaled f x y := by
  have hi : Integrable (uncurry (scaled f))
      ((volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc 0 3))) := by
    rw [Measure.prod_restrict]
    refine IntegrableOn.mono_set ?_ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (scaled_cont hc).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [strip, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3)]
  exact integral_integral_swap hi

/-- The hexagon is a fundamental domain with area 2√3. -/
theorem integral_hex (f : X 2 → ℝ) (h : Continuous f) (hp : periodic tri f) :
    (∫ x, f x ∂periodMeasure tri) = (∫ x in hex, f x) / (2 * Real.sqrt 3) := by
  rw [tri_integral_coords h, hex_rectangle h hp, rectangle_swap h]
  simp_rw [horizontal_mean hp]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun y => ∫ x in (-1 : ℝ)..1, scaled f x y) (by norm_num : (3:ℝ) ≠ 0),
    mul_zero, mul_one, smul_eq_mul]
  field_simp
  rw [sqrt3_sq]
  ring

end Milton.P11
