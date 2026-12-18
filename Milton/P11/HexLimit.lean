import Milton.P11.HexIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from regular points of the ideal hexagon to one common
finite stage of uniformly bounded continuous stress tests. -/
noncomputable section
namespace Milton.P11
open MeasureTheory Set Function Filter Milton.Elastic
open scoped Topology

def Regular (x : X 2) : Prop :=
  |x 0| < 1 ∧ |x 0| + |Real.sqrt 3 * x 1| < 2 ∧
    x 0 ≠ 0 ∧ |x 0| ≠ |Real.sqrt 3 * x 1|

private theorem avoid_vertical (c : ℝ) : ∀ᵐ z : X 2 ∂volume, z 0 ≠ c := by
  rw [ae_iff, volume_pi]
  refine measure_mono_null ?_ (Measure.pi_eval_preimage_null _ (i := 0)
    (measure_singleton c))
  exact fun x hx => not_not.mp hx

private theorem avoid_graph (c : ℝ → ℝ) (hc : Continuous c) :
    ∀ᵐ z : X 2 ∂volume, |Real.sqrt 3 * z 1| ≠ c (z 0) := by
  have hp := MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ)
  rw [← hp.map_eq, MeasurableEquiv.finTwoArrow.symm.measurableEmbedding.ae_map_iff]
  change ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), |Real.sqrt 3 * z.2| ≠ c z.1
  have hmeas : MeasurableSet {z : ℝ × ℝ | |Real.sqrt 3 * z.2| ≠ c z.1} := by
    exact (measurableSet_eq_fun
      (show Measurable (fun z : ℝ × ℝ => |Real.sqrt 3 * z.2|) by fun_prop)
      (hc.measurable.comp measurable_fst)).compl
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  apply ae_of_all
  intro x
  rw [ae_iff]
  refine measure_mono_null ?_
    ((Set.finite_singleton (-(c x) / Real.sqrt 3)).insert
      (c x / Real.sqrt 3) |>.measure_zero volume)
  intro y hy
  have h : |Real.sqrt 3 * y| = c x := not_not.mp hy
  have hpos : 0 ≤ c x := h ▸ abs_nonneg _
  rcases (abs_eq hpos).mp h with h₁ | h₂
  · exact Or.inl ((eq_div_iff sqrt3_pos.ne').mpr ((mul_comm _ _).trans h₁))
  · exact Or.inr ((eq_div_iff sqrt3_pos.ne').mpr ((mul_comm _ _).trans h₂))

theorem regular_ae : ∀ᵐ z ∂volume.restrict hex, Regular z := by
  filter_upwards [ae_restrict_mem hex_measurable, ae_restrict_of_ae (avoid_vertical 0),
    ae_restrict_of_ae (avoid_vertical 1), ae_restrict_of_ae (avoid_vertical (-1)),
    ae_restrict_of_ae (avoid_graph (fun t => 2 - |t|) (by fun_prop)),
    ae_restrict_of_ae (avoid_graph (fun t => |t|) (by fun_prop))] with z hz h₀ hp hn he hs
  refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, h₀, Ne.symm hs⟩
  · exact fun h => ((abs_eq zero_le_one).mp h).elim hp hn
  · intro h
    apply he
    linarith only [h]

theorem hex_limit (f : ℕ → ℕ → X 2 → ℝ) (C : ℝ)
    (hf : ∀ n j, Continuous (f n j)) (hp : ∀ n j, periodic tri (f n j))
    (hb : ∀ n j x, x ∈ hex → |f n j x| ≤ C)
    (hl : ∀ (j : ℕ → ℕ) (x : X 2), x ∈ hex → Regular x →
      Tendsto (fun n => f n (j n) x) atTop (𝓝 (idealCost x))) :
    ∃ n, ∀ j, (∫ x, f n j x ∂periodMeasure tri) ≤ 49 / 20 := by
  by_contra! h
  choose j hj using h
  have hlim : Tendsto (fun n => ∫ x in hex, f n (j n) x) atTop (𝓝 (∫ x in hex, idealCost x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun n => (hf n (j n)).aestronglyMeasurable
    · exact hex_integrable continuous_const
    · intro n
      filter_upwards [ae_restrict_mem hex_measurable] with x hx
      rw [Real.norm_eq_abs]
      exact hb _ _ _ hx
    · filter_upwards [ae_restrict_mem hex_measurable, regular_ae] with x hx hr
      exact hl j x hx hr
  have hgap : 49 / 20 ≤ (∫ x in hex, idealCost x) / (2 * Real.sqrt 3) := by
    apply ge_of_tendsto (hlim.div_const _)
    apply Eventually.of_forall
    intro n
    rw [← integral_hex _ (hf _ _) (hp _ _)]
    exact (hj n).le
  rw [ideal_integral, mul_div_cancel_left₀ _ (by positivity)] at hgap
  norm_num at hgap

end Milton.P11
