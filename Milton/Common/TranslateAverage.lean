import Milton.Defs.Elastic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of translated smooth functions

The shifts need only be measurable and almost everywhere contained in
a compact set. The weights need only lie in L¹. This allows both ray
averages of smooth functions and smooth regularization of rough fields.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {A E : Type} [MeasurableSpace A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure A} {σ : A → X d} {a : A → ℝ}
  {K : Set (X d)} {f : X d → E}

def translateAvg (μ : Measure A) (σ : A → X d) (a : A → ℝ) (f : X d → E) (x : X d) : E :=
  ∫ y, a y • f (x + σ y) ∂μ

theorem integrable_translateAvg (hσ : Measurable σ) (ha : Integrable a μ)
    (hK : IsCompact K) (hmem : ∀ᵐ y ∂μ, σ y ∈ K)
    (hf : Continuous f) (x : X d) :
    Integrable (fun y => a y • f (x + σ y)) μ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hf.comp (continuous_const.add continuous_id) : Continuous (fun z => f (x + z))).continuousOn
  apply (ha.norm.mul_const C).mono'
  · exact ha.aestronglyMeasurable.smul
      (hf.stronglyMeasurable.comp_measurable (measurable_const.add hσ)).aestronglyMeasurable
  · filter_upwards [hmem] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ hy) (norm_nonneg _)

theorem hasFDerivAt_translateAvg (hσ : Measurable σ) (ha : Integrable a μ)
    (hK : IsCompact K) (hmem : ∀ᵐ y ∂μ, σ y ∈ K) (hs : ContDiff ℝ 1 f) (x : X d) :
    HasFDerivAt (translateAvg μ σ a f) (translateAvg μ σ a (fderiv ℝ f) x) x := by
  let B := Metric.closedBall x 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hdf := hs.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (hB.prod hK).exists_bound_of_continuousOn
    (hdf.comp (continuous_fst.add continuous_snd)).continuousOn
  have hi := integrable_translateAvg hσ ha hK hmem hs.continuous
  have hd := integrable_translateAvg hσ ha hK hmem hdf
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun z y => a y • f (z + σ y)) (s := B)
    (F' := fun z y => a y • fderiv ℝ f (z + σ y)) (bound := fun y => ‖a y‖ * C)
    (μ := μ) (x₀ := x)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun z => (hi z).aestronglyMeasurable)
    (hi x) (hd x).aestronglyMeasurable ?_ (ha.norm.mul_const C) ?_
  · filter_upwards [hmem] with y hy z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (z,σ y) ⟨hz,hy⟩) (norm_nonneg _)
  · filter_upwards with y z _
    exact (((hs.differentiable one_ne_zero) (z + σ y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (σ y))).const_smul (a y)

theorem contDiff_translateAvg (hσ : Measurable σ) (ha : Integrable a μ)
    (hK : IsCompact K) (hmem : ∀ᵐ y ∂μ, σ y ∈ K)
    (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (translateAvg μ σ a f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (translateAvg μ σ a f) from
      fun x => (hasFDerivAt_translateAvg hσ ha hK hmem (hs.of_le (by simp)) x).differentiableAt).continuous
  | succ n ih =>
    have hd := hasFDerivAt_translateAvg hσ ha hK hmem (hs.of_le (by simp))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (translateAvg μ σ a f) = translateAvg μ σ a (fderiv ℝ f) from
      funext fun x => (hd x).fderiv]
    exact ih (hs.fderiv_right (by simp))

theorem fderiv_translateAvg_apply [CompleteSpace E] (hσ : Measurable σ)
    (ha : Integrable a μ) (hK : IsCompact K) (hmem : ∀ᵐ y ∂μ, σ y ∈ K)
    (hs : ContDiff ℝ 1 f) (x u : X d) :
    fderiv ℝ (translateAvg μ σ a f) x u =
      translateAvg μ σ a (fun z => fderiv ℝ f z u) x := by
  rw [(hasFDerivAt_translateAvg hσ ha hK hmem hs x).fderiv]
  unfold translateAvg
  rw [ContinuousLinearMap.integral_apply
    (integrable_translateAvg hσ ha hK hmem (hs.continuous_fderiv one_ne_zero) x)]
  rfl

end Milton.Elastic
