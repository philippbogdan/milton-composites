import Milton.P4.Spread

/-! A nonnegative cost function on a chamber sums the energies of all
copies. Restricting it to the part outside a coating computes the exact
energy in the phase discarded by the saturated coating. -/

noncomputable section
namespace Milton.P4.Motion

open Milton.P6 MeasureTheory Filter Set
open scoped Milton.P6 Classical InnerProductSpace

variable {U : Set T} [hMU : Fact (MeasurableSet U)]
    (hU : ∀ᵐ x : T, ∃! r : Motion, r.inv.act x ∈ U)
    {S : Set T} [hMS : Fact (MeasurableSet S)]

private def energy (D : Ix → W) (x : T) := ∑ i, ∑ j, ‖D i j x‖ ^ 2

private theorem scalar_int (v : H) : Integrable (fun x : T => ‖v x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

private theorem energy_int (D : Ix → W) : Integrable (energy D) volume :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => scalar_int (D i j)

private theorem energy_total (D : Ix → W) : (∫ x : T, energy D x) = ∑ i, ‖D i‖ ^ 2 := by
  unfold energy
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => scalar_int (D i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ (fun j _ => scalar_int (D i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)

private theorem energy_off (D : Ix → W) :
    (∫ x in Sᶜ, energy D x) = ∑ i, ‖D i - (phase S).starProjection (D i)‖ ^ 2 := by
  let E := fun i => D i - (phase S).starProjection (D i)
  rw [← energy_total E, ← integral_indicator hMS.out.compl]
  have he (i j : Ix) :
      ∀ᵐ x : T, E i j x = if x ∈ S then 0 else D i j x := by
    change ∀ᵐ x : T, (D i j - (phase S).starProjection (D i) j) x = _
    filter_upwards [Lp.coeFn_sub (D i j) ((phase S).starProjection (D i) j),
      phase_apply S (D i) j] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    split <;> simp
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with x hx
  by_cases h : x ∈ S <;> simp [indicator, energy, hx, h]

omit hMU in
include hU in
private theorem chamber_integral (g : T → ℝ) (hg : Integrable g volume) (S : Set T)
    (hs : MeasurableSet S) (hsub : S ⊆ U) :
    (∫ x in S, ∑ r : Motion, g (r.act x)) = ∫ x in saturation S, g x := by
  let k := fun r : Motion => (r.inv.act ⁻¹' S : Set T).indicator g
  have hk (r : Motion) : MeasurableSet (r.inv.act ⁻¹' S : Set T) :=
    hs.preimage r.inv.continuous_act.measurable
  have he (r : Motion) : (∫ x in S, g (r.act x)) = ∫ y : T, k r y := by
    have e : r.act '' S = (r.inv.act ⁻¹' S : Set T) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · exact fun hy => ⟨r.inv.act y, hy, r.act_inv _⟩
    rw [← r.preserve.setIntegral_image_emb r.homeo.measurableEmbedding, e]
    exact (integral_indicator (hk r)).symm
  have hi (r : Motion) : Integrable (fun x : T => g (r.act x)) (volume.restrict S) :=
    (r.preserve.integrable_comp_of_integrable hg).integrableOn
  rw [integral_finsetSum (f := fun (r : Motion) (x : T) => g (r.act x)) _ (fun r _ => hi r)]
  simp_rw [he]
  rw [← integral_finsetSum (f := k) _ (fun r _ => hg.indicator (hk r)),
    ← integral_indicator (measurable_saturation hs)]
  apply integral_congr_ae
  filter_upwards [hU] with x hx
  obtain ⟨r, hr⟩ := hx.exists
  rw [Finset.sum_eq_single r]
  · simp [k, indicator, mem_saturation_iff hx hr hsub]
  · intro q _ hn
    have hq : q.inv.act x ∉ S := fun h => hn (hx.unique (hsub h) hr)
    simp [k, indicator, hq]
  · simp

include hU hMU in
private theorem chamber_cost (g : T → ℝ) (hg : Integrable g volume) (hg' : ∀ x, 0 ≤ g x) :
    ∃ C : T → ℝ, Integrable C volume ∧ (∀ x, 0 ≤ C x) ∧
      (∫ x in U, C x) = (∫ x : T, g x) ∧
      ∀ S : Set T, MeasurableSet S → S ⊆ U →
        (∫ x in U \ S, C x) = ∫ x in (saturation S)ᶜ, g x := by
  refine ⟨fun x => ∑ r : Motion, g (r.act x), ?_, ?_, ?_, ?_⟩
  · have hi (r : Motion) : Integrable (fun x : T => g (r.act x)) volume :=
      r.preserve.integrable_comp_of_integrable hg
    exact integrable_finsetSum (f := fun (r : Motion) (x : T) => g (r.act x)) _ fun r _ => hi r
  · intro x
    exact Finset.sum_nonneg fun _ _ => hg' _
  · have he : saturation U =ᵐ[volume] univ := by
      filter_upwards [hU] with x hx
      simp only [saturation, mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact hx.exists
    rw [chamber_integral hU g hg U hMU.out Subset.rfl, setIntegral_congr_set he,
      setIntegral_univ]
  · intro S hs hsub
    have he : saturation (U \ S) =ᵐ[volume] (saturation S)ᶜ := by
      filter_upwards [hU] with x hx
      obtain ⟨r, hr⟩ := hx.exists
      simp only [Set.mem_compl_iff, mem_saturation_iff hx hr hsub,
        mem_saturation_iff hx hr (show U \ S ⊆ U from sdiff_subset)]
      simp [hr]
    rw [chamber_integral hU g hg (U \ S) (hMU.out.diff hs) sdiff_subset,
      setIntegral_congr_set he]

include hU hMU in
theorem spread_cost (D : Ix → W) :
    ∃ C : T → ℝ, Integrable C volume ∧ (∀ x, 0 ≤ C x) ∧
      (∫ x in U, C x) = ∑ i, ‖D i‖ ^ 2 ∧
      ∀ S : Set T, ∀ _hs : MeasurableSet S, S ⊆ U →
        ∀ _ht : Fact (MeasurableSet (saturation S)),
        (∫ x in U \ S, C x) =
          ∑ i, ‖D i - (phase (saturation S)).starProjection (D i)‖ ^ 2 := by
  have hp (x : T) : 0 ≤ energy D x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨C, hi, hc, he, hs⟩ := chamber_cost hU (energy D) (energy_int D) hp
  refine ⟨C, hi, hc, he.trans (energy_total D), ?_⟩
  intro S hm hsub ht
  letI : Fact (MeasurableSet (saturation S)) := ht
  exact (hs S hm hsub).trans (energy_off D)

end Milton.P4.Motion
