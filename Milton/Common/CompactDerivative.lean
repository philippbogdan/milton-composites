import Milton.Common.PartialDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Zero mean of compactly supported derivatives

The mean on physical space is invariant under translations. For a
compactly supported C¹ field, the integrable bound needed to differentiate
this identity is obtained on the support enlarged by a closed unit ball.
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise

variable {d : ℕ}

theorem integral_fderiv_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : X d → E} (hs : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (u : X d) : (∫ x, fderiv ℝ f x u) = 0 := by
  let A := tsupport f
  let B := Metric.closedBall (0 : X d) 1
  let K := A + (fun x : X d => -x) '' B
  have hA : IsCompact A := hc
  have hB : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact K := hA.add (hB.image continuous_neg)
  have hdf := hs.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn hdf.continuousOn
  let b : X d → ℝ := K.indicator (fun _ => max C 0)
  have hb : Integrable b := (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)
  have hi : Integrable f := hs.continuous.integrable_of_hasCompactSupport hc
  have hId : Integrable (fderiv ℝ f) := hdf.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have hbound (x : X d) : ∀ a ∈ B, ‖fderiv ℝ f (x+a)‖ ≤ b x := by
    intro a ha
    by_cases hx : x + a ∈ A
    · have hxK : x ∈ K := by
        exact Set.mem_add.mpr ⟨x+a,hx,-a,mem_image_of_mem _ ha,add_neg_cancel_right x a⟩
      rw [show b x = max C 0 by exact Set.indicator_of_mem hxK _]
      exact (hC _ hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hd : HasFDerivAt (fun a => ∫ x, f (x + a))
      (∫ x, fderiv ℝ f x) (0 : X d) := by
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (F := fun (a x : X d) => f (x+a))
      (F' := fun (a x : X d) => fderiv ℝ f (x+a)) (bound := b)
      (μ := volume) (s := B) (x₀ := 0)
      (Metric.closedBall_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun a =>
        (hs.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (by simpa using hi) (by simpa using hId.aestronglyMeasurable)
      (Eventually.of_forall hbound) hb
      (Eventually.of_forall fun x a _ =>
        ((hs.differentiable one_ne_zero) (x+a)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).const_add x))
    simpa only [add_zero] using h
  have he : (fun a => ∫ x, f (x+a)) = (fun _ : X d => ∫ x, f x) :=
    funext (integral_add_right_eq_self f)
  rw [he] at hd
  rw [← ContinuousLinearMap.integral_apply hId u, hd.unique (hasFDerivAt_const _ _)]
  rfl

theorem integral_partialX_compact {f : X d → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i : Fin d) :
    (∫ x, partialX i f x) = 0 :=
  integral_fderiv_compact (hs.of_le (by simp)) hc _

theorem compact_partialX {f : X d → ℝ} (hc : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialX i f) :=
  hc.fderiv_apply ℝ _

end Milton.Elastic
