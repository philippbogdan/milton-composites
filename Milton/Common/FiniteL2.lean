import Milton.Common.L2Bound

/-! Bounds for integrations against fixed finite measures. -/
noncomputable section
namespace Milton.Elastic

open MeasureTheory Set

variable {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B}

theorem finite_integral_sq_bound [IsFiniteMeasure μ] {g : A → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ)^2 ≤ (μ.real univ + 1) * ∫ x, g x^2 ∂μ := by
  let a := ∫ x, g x ∂μ
  let m := μ.real univ
  have hm : 0 < m + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have h₁ := (hg.integrable (by norm_num)).const_mul (2*a*(m+1))
  have h₂ : Integrable (fun _ => a^2) μ := integrable_const _
  have h₃ := hg.integrable_sq.const_mul ((m+1)^2)
  have h := integral_mono (h₁.sub h₂) h₃ (show (fun x => 2*a*(m+1)*g x - a^2) ≤
      (fun x => (m+1)^2*g x^2) from fun x => by
        dsimp
        nlinarith [sq_nonneg ((m+1)*g x-a)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const, smul_eq_mul,
    integral_const_mul] at h
  change 2*a*(m+1)*a - m*a^2 ≤ (m+1)^2 * (∫ x, g x^2 ∂μ) at h
  apply le_of_mul_le_mul_left _ hm
  change (m+1)*a^2 ≤ (m+1)*((m+1)*(∫ x, g x^2 ∂μ))
  linarith [sq_nonneg a]

namespace L2Bound
variable {cost : I → ℝ} {u : I → A × B → ℝ}

theorem integrate [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : L2Bound (μ.prod ν) cost u) :
    L2Bound μ cost (fun i x => ∫ y, u i (x,y) ∂ν) := by
  obtain ⟨C,hC,h⟩ := hu
  let m := ν.real univ + 1
  have hm : 0 ≤ m := add_nonneg measureReal_nonneg zero_le_one
  refine ⟨m*C, mul_nonneg hm hC, fun i => ?_⟩
  obtain ⟨hi,hb⟩ := h i
  have hs := (hi.integrable (by norm_num)).integral_prod_left.aestronglyMeasurable
  have hg := hi.integrable_sq.integral_prod_left.const_mul m
  have hle : (fun x => (∫ y, u i (x,y) ∂ν)^2) ≤ᵐ[μ]
      (fun x => m * ∫ y, u i (x,y)^2 ∂ν) := by
    filter_upwards [(hi.integrable (by norm_num)).prod_right_ae, hi.integrable_sq.prod_right_ae]
      with x hx hx'
    exact finite_integral_sq_bound
      ((memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hx')
  have hj : Integrable (fun x => (∫ y, u i (x,y) ∂ν)^2) μ := by
    apply hg.mono' (hs.pow 2)
    filter_upwards [hle] with x hx
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hs).mpr hj, (integral_mono_ae hj hg hle).trans ?_⟩
  rw [integral_const_mul, ← integral_prod _ hi.integrable_sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hm

theorem mul_compact [TopologicalSpace A] [OpensMeasurableSpace A] {K : Set A}
    {v : I → A → ℝ} (hv : L2Bound μ cost v) (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) {g : A → ℝ} (hg : Continuous g) :
    L2Bound μ cost (fun i x => g x * v i x) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine hv.mul_left hg.aestronglyMeasurable (B := C) ?_
  exact hm.mono fun x hx => (Real.norm_eq_abs (g x)) ▸ hC x hx

end L2Bound
end Milton.Elastic
