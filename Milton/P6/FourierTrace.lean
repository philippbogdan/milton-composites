import Milton.P6.Waves

/-!
The sum over spatial directions of the diagonal blocks of the gradient
projection removes exactly the constant Fourier mode. We prove it first
on modes and use self-adjointness to pass to arbitrary L² functions.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

private def frequencySq (k : Fin 3 → ℤ) : ℂ := ∑ j, (k j : ℂ) ^ 2

private theorem frequencySq_ne {k : Fin 3 → ℤ} (hk : k ≠ 0) : frequencySq k ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : 0 < ∑ i, (k i : ℝ)^2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj)⟩
  simpa [frequencySq] using (Complex.ofReal_ne_zero.mpr h.ne')

/-- The projection matrix on a nonconstant Fourier mode is k kᵀ / |k|².
Clearing the denominator also makes the identity valid at k = 0. -/
theorem project_mode (k : Fin 3 → ℤ) (i : Fin 3) :
    (∑ j, (k j : ℂ) ^ 2) • G.starProjection (axis i (mode k)) =
      (k i : ℂ) • polar k (mode k) := by
  have hs (j : Fin 3) : (k j : ℂ) • G.starProjection (axis i (mode k)) =
      (k i : ℂ) • G.starProjection (axis j (mode k)) := by
    have h := G.starProjection_apply_eq_zero_iff.mpr (skew_mode_mem j i k)
    rwa [skew_apply, map_sub, map_smul, map_smul, sub_eq_zero] at h
  have hp : ∑ j, (k j : ℂ) • G.starProjection (axis j (mode k)) = polar k (mode k) := by
    simp only [← G.starProjection.map_smul, ← map_sum]
    have he : ∑ j, (k j : ℂ) • axis j (mode k) = polar k (mode k) := by
      rw [← sum_axis (polar k (mode k))]
      simp only [polar_apply, map_smul]
    rw [he, Submodule.starProjection_eq_self_iff.mpr (polar_mode_mem k)]
  rw [Finset.sum_smul, ← hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq, mul_smul, hs j, smul_comm]

private def diagSum (f : H) : H := ∑ i, G.starProjection (axis i f) i

private theorem diagSum_mode {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    diagSum (mode k) = mode k := by
  apply smul_right_injective H (frequencySq_ne hk)
  simp only [diagSum, Finset.smul_sum]
  rw [frequencySq, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun v : W => v i) (project_mode k i)
  simpa only [PiLp.smul_apply, polar_apply, sq, mul_smul] using h

private theorem diagSum_zero : diagSum (mode 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [G.starProjection_apply_eq_zero_iff.mpr (axis_mode_zero_mem i)]
  rfl

private theorem diagSum_selfadjoint (u v : H) :
    ⟪diagSum u, v⟫_ℂ = ⟪u, diagSum v⟫_ℂ := by
  unfold diagSum
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_axis, G.inner_starProjection_left_eq_right,
    ← inner_conj_symm, inner_axis, inner_conj_symm]

/-- Trace over the three spatial indices removes the mean. -/
theorem projection_trace (f : H) :
    ∑ i, G.starProjection (axis i f) i = f - ⟪mode 0, f⟫_ℂ • mode 0 := by
  change diagSum f = _
  apply (mFourierBasis (d := Fin 3)).repr.injective
  apply lp.ext
  funext k
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coe_mFourierBasis]
  change ⟪mode k, diagSum f⟫_ℂ = ⟪mode k, f - ⟪mode 0, f⟫_ℂ • mode 0⟫_ℂ
  rw [← diagSum_selfadjoint, inner_sub_right, inner_smul_right]
  by_cases h : k = 0
  · subst k
    rw [diagSum_zero, inner_zero_left, inner_self_eq_norm_sq_to_K, mode_norm]
    simp
  · rw [diagSum_mode h, mode_inner h, mul_zero, sub_zero]

/-- The Fourier trace identity, including the zero-frequency correction. -/
theorem fourier_trace (f : H) :
    ∑ i : Fin 3, ‖G.starProjection (axis i f)‖ ^ 2 =
      ‖f‖ ^ 2 - ‖⟪mode 0, f⟫_ℂ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub]
  calc
    _ = ⟪∑ i, G.starProjection (axis i f) i, f⟫_ℂ := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [← inner_axis]
      have h := G.inner_starProjection_left_eq_right (G.starProjection (axis i f)) (axis i f)
      rw [Submodule.starProjection_eq_self_iff.mpr (G.starProjection_apply_mem _)] at h
      rw [h, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    _ = _ := by
      rw [projection_trace, inner_sub_left, inner_smul_left, Complex.conj_mul',
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_pow, Complex.ofReal_pow]

end Milton.P6
