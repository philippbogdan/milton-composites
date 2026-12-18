import Milton.P3.TrialError
import Milton.P3.Solution

/-!
The finite certificates are equivalent to simultaneous approximation
by exact binary cells. The order of the choices matters in both directions.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

private theorem trial_one {A : Set T} [ha : Fact (MeasurableSet A)]
    {s : ℂ → ℂ} {r : Reading} (hr : r.1 ∈ Ω)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hc : ∀ i, ‖output A r i - goal s r i‖ < ε / 2) :
    ∃ u : Trial, u.Fits s r ε ∧ defect A u r.1 ^ 2 < η := by
  let b := 1 + ‖r.1 - 1‖
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : Tendsto (fun t : ℝ => (b * t + t)^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
      (show Continuous (fun t : ℝ => (b * t + t)^2) by fun_prop).tendsto 0
  have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  obtain ⟨δ, hδ₀, hδ, hd⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ht'.eventually_lt_const (half_pos hε)).and (ht.eventually_lt_const hη))).exists
  let E := electric A r.1 r.2
  let J := current A r.1 r.2
  have h : Solves A r.1 r.2 E J := solution ha.out hr r.2
  obtain ⟨u,hu,hv,he,hj⟩ := trial_approx h.1 h.2.1 hδ₀
  refine ⟨u,⟨hu,hv,?_⟩,?_⟩
  · intro i
    rw [← embed_mean]
    have he' := mean_change_le (embed u.J) J i
    rw [norm_sub_rev (embed u.J) J] at he'
    exact (norm_sub_le_norm_sub_add_norm_sub _ (mean J i) _).trans_lt
      ((add_lt_add ((he'.trans_lt hj).trans hδ) (hc i)).trans_eq (add_halves ε))
  · have hJ : fieldLaw r.1 (phase A) E = J := (fieldLaw_eq h.2.2).symm
    have hbound : defect A u r.1 ≤ b * δ + δ := by
      unfold defect
      apply (norm_sub_le_norm_sub_add_norm_sub _ (fieldLaw r.1 (phase A) E) _).trans
      rw [← fieldLaw_sub, hJ]
      apply add_le_add _ hj.le
      apply (fieldLaw_norm _ _ _).trans
      rw [norm_sub_rev (embed u.E) E]
      exact mul_le_mul_of_nonneg_left he.le hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_lt hd

theorem finite_test {f : ℝ} {s : ℂ → ℂ} (h : FiniteFit f s) : Test f s := by
  intro D hD ε hε
  obtain ⟨A,ha,hf,hc⟩ := h D hD (ε/2) (half_pos hε)
  let : Fact (MeasurableSet A) := ⟨ha⟩
  let η := ε / ((D.card : ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  have help (r : Reading) :
      ∃ u : Trial, r ∈ D → u.Fits s r ε ∧ defect A u r.1 ^ 2 < η := by
    by_cases hr : r ∈ D
    · obtain ⟨u,hu⟩ := trial_one (A := A) (s := s) (hD r hr) hε hη (hc r hr)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨⟨0,0⟩,fun h' => (hr h').elim⟩
  choose u hu using help
  have hsum : totalCost D u (bit A) < ε := by
    rw [totalCost_bit]
    calc
      _ ≤ ∑ _r ∈ D, η := Finset.sum_le_sum fun r hr => (hu r hr).2.le
      _ = (D.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((D.card : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨p,hp,hcost⟩ := approx_totalCost D u ha hsum
  rw [hf] at hp
  exact ⟨p,u,hp,fun r hr => (hu r hr).1,hcost⟩

private theorem fit_small {s : ℂ → ℂ} {r : Reading} (hr : r.1 ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (A : Set T) [Fact (MeasurableSet A)] (u : Trial),
      u.Fits s r δ → defect A u r.1 ^ 2 < δ →
        ∀ i, ‖output A r i - goal s r i‖ < ε := by
  obtain ⟨c,hc,hc'⟩ := residual r.1 hr
  have ht : Tendsto (fun t : ℝ => c * Real.sqrt t + t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      (show Continuous (fun t : ℝ => c * Real.sqrt t + t) by fun_prop).tendsto 0
  filter_upwards [ht.eventually_lt_const hε] with δ hd
  intro A hA u hu he i
  have hsol := solution hA.out hr r.2
  have hb := hc' A r.2 (embed u.E) (embed u.J) (voltage_valid hu.1)
    (balanced_valid hu.2.1) _ _ hsol
  have hj : ‖current A r.1 r.2 - embed u.J‖ ≤ c * defect A u r.1 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hs := Real.sqrt_lt_sqrt (sq_nonneg _) he
  rw [Real.sqrt_sq (show 0 ≤ defect A u r.1 from norm_nonneg _)] at hs
  have hmean := (mean_change_le (current A r.1 r.2) (embed u.J) i).trans hj
  rw [embed_mean] at hmean
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x : T, u.J i x) _).trans_lt ?_
  exact (add_lt_add (hmean.trans_lt (mul_lt_mul_of_pos_left hs hc)) (hu.2.2 i)).trans hd

theorem test_finite {f : ℝ} (hf : f ∈ Icc 0 1) {s : ℂ → ℂ} (h : Test f s) :
    FiniteFit f s := by
  intro D hD ε hε
  have hev := (eventually_all_finset D).mpr (fun r hr => fit_small (s := s) (hD r hr) hε)
  obtain ⟨δ,hδ,hfit⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hev).exists
  obtain ⟨p,u,hp,hu,hcost⟩ := h D hD δ hδ
  obtain ⟨A,ha,hfA,hle⟩ := round_all D u hf hp
  let : Fact (MeasurableSet A) := ⟨ha⟩
  have hsum : (∑ r ∈ D, defect A (u r) r.1 ^ 2) < δ :=
    (totalCost_bit D u A).symm.trans_lt (hle.trans_lt hcost)
  refine ⟨A,ha,hfA,fun r hr => hfit r hr A (u r) (hu r hr) ?_⟩
  exact (Finset.single_le_sum (f := fun r => defect A (u r) r.1 ^ 2)
    (fun _ _ => sq_nonneg _) hr).trans_lt hsum

end Milton.P3
