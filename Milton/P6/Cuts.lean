import Milton.P6.Oscillation
import Milton.P6.Widths
import Mathlib.Tactic.Abel

/-!
Exact material cuts.  The projection error of a modulated jump vanishes
at a fixed width. Tuning the width for exact volume costs a vanishing
L² correction because the old and new stripes are nested.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter UnitAddTorus Set
open scoped Topology Classical InnerProductSpace ENNReal

/-- Test whether a normal jump is a gradient. -/
def polarTest : WaveTest :=
  AddMonoidHom.mk' (fun d => Gᗮ.starProjection.comp (polar d)) (by
    intro a b
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    apply PiLp.ext
    intro i
    simp [add_smul])

theorem polarTest_mode (k : Fin 3 → ℤ) : polarTest k (mode k) = 0 :=
  Gᗮ.starProjection_apply_eq_zero_iff.mpr
    (G.le_orthogonal_orthogonal (polar_mode_mem k))

/-- Test whether a tangential jump is divergence free. -/
def skewTest (i j : Fin 3) : WaveTest :=
  AddMonoidHom.mk' (fun d => G.starProjection.comp (skew i j d)) (by
    intro a b
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    simp only [skew_apply, Pi.add_apply, Int.cast_add, add_smul]
    abel)

theorem skewTest_mode (i j : Fin 3) (k : Fin 3 → ℤ) : skewTest i j k (mode k) = 0 :=
  G.starProjection_apply_eq_zero_iff.mpr (skew_mode_mem i j k)

variable {d : Fin 3 → ℤ} {S : Set T} {θ : ℝ}

/-- The mean of each normal increment is controlled by its orthogonal
projection error. -/
private theorem polarTest_mean (i : Fin 3) (d : Fin 3 → ℤ) (w : H) :
    ⟪axis i (mode 0), polarTest d w⟫_ℂ = (d i : ℂ) * ⟪mode 0, w⟫_ℂ := by
  change ⟪axis i (mode 0), Gᗮ.starProjection (polar d w)⟫_ℂ = _
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (axis_mode_zero_mem i),
    ← inner_conj_symm, inner_axis, inner_conj_symm, polar_apply, inner_smul_right]

theorem slice_oscillation (R : WaveTest) (hR : ∀ k, R k (mode k) = 0)
    (hd : d ≠ 0) (hS : MeasurableSet S) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => R d (mask (slice d n S θ) - (θ : ℂ) • mask S)) atTop (𝓝 0) := by
  simpa only [slice, stripe, volume_band hθ] using oscillation R hR hd hS (measurable_band θ)

theorem slice_volume_tendsto (hd : d ≠ 0) (hS : MeasurableSet S) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => volume.real (slice d n S θ) - θ * volume.real S) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  change d i ≠ 0 at hi
  have hi' : (d i : ℂ) ≠ 0 := by exact_mod_cast hi
  have h := slice_oscillation polarTest polarTest_mode hd hS hθ
  have hh := (tendsto_const_nhds (x := axis i (mode 0))).inner (𝕜 := ℂ) h
  have hm := hh.const_mul (d i : ℂ)⁻¹
  have h0 : Tendsto (fun n => (volume.real (slice d n S θ) : ℂ) -
        (θ : ℂ) * (volume.real S : ℂ)) atTop (𝓝 0) := by
    simpa only [polarTest_mean, inv_mul_cancel_left₀ hi', inner_sub_right,
      inner_smul_right, mask_inner (measurable_slice hS _ _ _), mask_inner hS,
      inner_zero_right, mul_zero] using hm
  simpa [Function.comp_def, Complex.mul_re] using (Complex.continuous_re.tendsto 0).comp h0

/-- Shrinking or enlarging a family of stripes gives a nested family.
Thus the squared L² adjustment equals the absolute volume error. -/
theorem slice_correction (hd : d ≠ 0) (hS : MeasurableSet S) (hθ : θ ∈ Icc (0:ℝ) 1)
    (r : ℕ → ℝ) (hr : ∀ n, volume.real (slice d n S (r n)) = θ * volume.real S) :
    Tendsto (fun n => mask (slice d n S (r n)) - mask (slice d n S θ)) atTop (𝓝 0) := by
  have hn (n : ℕ) :
      ‖mask (slice d n S (r n)) - mask (slice d n S θ)‖ =
      Real.sqrt |volume.real (slice d n S θ) - θ * volume.real S| := by
    have hcmp := (le_total θ (r n)).imp (slice_mono d n S) (slice_mono d n S)
    rw [mask, mask, norm_indicator2_sub (measurable_slice hS d n (r n))
      (measurable_slice hS d n θ) hcmp, hr n, abs_sub_comm]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [hn, abs_zero, Real.sqrt_zero] using (slice_volume_tendsto hd hS hθ).abs.sqrt

theorem adjusted_oscillation (R : WaveTest) (hR : ∀ k, R k (mode k) = 0)
    (hd : d ≠ 0) (hS : MeasurableSet S) (hθ : θ ∈ Icc (0:ℝ) 1)
    (r : ℕ → ℝ) (hr : ∀ n, volume.real (slice d n S (r n)) = θ * volume.real S) :
    Tendsto (fun n => R d (mask (slice d n S (r n)) - (θ : ℂ) • mask S)) atTop (𝓝 0) := by
  have h₁ := ((R d).continuous.tendsto 0).comp (slice_correction hd hS hθ r hr)
  have h₂ := slice_oscillation R hR hd hS hθ
  simpa only [Function.comp_apply, ← map_add, sub_add_sub_cancel, map_zero, zero_add]
    using h₁.add h₂

/-- The exact split and all error bounds hold at once. The integer
frequency can be chosen above any given threshold M. -/
theorem fine_stripes (d : Fin 3 → ℤ) (hd : d ≠ 0) (S : Set T)
    (hS : MeasurableSet S) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ n ≥ M, ∃ r ∈ Icc (0:ℝ) 1, volume.real (slice d n S r) = θ * volume.real S ∧
      (let w := mask (slice d n S r) - (θ:ℂ) • mask S
       ‖Gᗮ.starProjection (polar d w)‖ < ε ∧
        ∀ i j, ‖G.starProjection (skew i j d w)‖ < ε) := by
  choose r hr hv using fun n => exact_width hd n hS hθ
  let w (n : ℕ) := mask (slice d n S (r n)) - (θ:ℂ) • mask S
  have good (R : WaveTest) (hR : ∀ k, R k (mode k) = 0) :
      ∀ᶠ n in atTop, ‖R d (w n)‖ < ε := by
    simpa only [w, dist_zero_right] using
      Metric.tendsto_nhds.mp (adjusted_oscillation R hR hd hS hθ r hv) ε hε
  have hall : ∀ᶠ n in atTop, ∀ i j, ‖skewTest i j d (w n)‖ < ε :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      good (skewTest i j) (skewTest_mode i j)
  obtain ⟨n, hn, hp, ht⟩ :=
    ((eventually_ge_atTop M).and ((good polarTest polarTest_mode).and hall)).exists
  exact ⟨n, hn, r n, hr n, hv n, hp, ht⟩

theorem stripes (d : Fin 3 → ℤ) (hd : d ≠ 0) (S : Set T) (hS : MeasurableSet S)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ A ⊆ S, MeasurableSet A ∧ volume.real A = θ * volume.real S ∧
      (let w := mask A - (θ:ℂ) • mask S
       ‖Gᗮ.starProjection (polar d w)‖ < ε ∧
        ∀ i j, ‖G.starProjection (skew i j d w)‖ < ε) := by
  obtain ⟨n, _, r, _, h⟩ := fine_stripes d hd S hS θ hθ ε hε 0
  exact ⟨slice d n S r, inter_subset_left, measurable_slice hS d n r, h⟩

end Milton.P6
