import Milton.Defs.P6Cell

/-!
Select an exact amount of the material with the smallest prescribed cost.
A second quantile in one circle coordinate resolves ties, including plateaux
of positive measure. This does not require an irrational fraction to have
a finite expansion in any base.
-/

noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

/-- The first level at which the distribution reaches f, with endpoints allowed. -/
theorem quantile {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) (hg : Measurable g) {a b : ℝ} (hab : a ≤ b) (h : ∀ x, g x ∈ Icc a b)
    {f : ℝ} (hf : f ∈ Icc 0 (μ.real univ)) :
    ∃ t : ℝ, μ.real {x | g x < t} ≤ f ∧ f ≤ μ.real {x | g x ≤ t} := by
  let A (r : ℝ) := {x | g x ≤ r}
  have hmon : Monotone A := fun _ _ huv _ hx => le_trans hx huv
  have hmeas (r : ℝ) : MeasurableSet (A r) := measurableSet_le hg measurable_const
  let S := {r : ℝ | a ≤ r ∧ f ≤ μ.real (A r)}
  have hs : S.Nonempty := by
    refine ⟨b, hab, ?_⟩
    have : A b = univ := eq_univ_of_forall (fun x => (h x).2)
    rw [this]
    exact hf.2
  have hb : BddBelow S := ⟨a, fun _ hr => hr.1⟩
  let t := sInf S
  refine ⟨t, ?_, ?_⟩
  · obtain ⟨u, hu, hut, htu⟩ := exists_seq_strictMono_tendsto t
    have e : {x | g x < t} = ⋃ n, A (u n) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun hx => (htu.eventually_const_lt hx).exists.imp (fun _ h' => h'.le),
        fun ⟨n, hn⟩ => lt_of_le_of_lt hn (hut n)⟩
    rw [e]
    have lim := tendsto_measure_iUnion_atTop (μ := μ) (hmon.comp hu.monotone)
    apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)
    refine Eventually.of_forall fun n => ?_
    change μ.real (A (u n)) ≤ f
    by_cases hn : a ≤ u n
    · by_contra! hgt
      exact (not_le.mpr (hut n)) (csInf_le hb ⟨hn,hgt.le⟩)
    · have ha : A (u n) = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
        hn (le_trans (h x).1 hx)
      rw [ha, measureReal_empty]
      exact hf.1
  · obtain ⟨u, hu, hut, htu⟩ := exists_seq_strictAnti_tendsto t
    have e : {x | g x ≤ t} = ⋂ n, A (u n) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hx n => le_trans hx (hut n).le,
        fun hx => ge_of_tendsto htu (Eventually.of_forall hx)⟩
    rw [e]
    have lim := tendsto_measure_iInter_atTop (μ := μ) (s := A ∘ u)
      (fun n => (hmeas _).nullMeasurableSet) (hmon.comp_antitone hu.antitone)
      ⟨0, measure_ne_top _ _⟩
    apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨r, hr, hn⟩ := exists_lt_of_csInf_lt hs (hut n)
    exact hr.2.trans (measureReal_mono (hmon hn.le))

private def xCoord (x : T) : ℝ := (AddCircle.measurableEquivIco 1 0 (x 0)).val

private theorem measurable_xCoord : Measurable xCoord :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
    (measurable_pi_apply 0))

private theorem xCoord_range (x : T) : xCoord x ∈ Icc 0 1 := by
  have h := (AddCircle.measurableEquivIco 1 0 (x 0)).property
  exact ⟨h.1, h.2.le.trans_eq (zero_add _)⟩

private theorem xCoord_null (t : ℝ) : volume {x : T | xCoord x = t} = 0 := by
  by_cases he : ∃ y : T, xCoord y = t
  · obtain ⟨y, rfl⟩ := he
    have : NullSingletonClass (volume : Measure UnitAddCircle) := by
      change NullSingletonClass (AddCircle.haarAddCircle (T := 1))
      infer_instance
    have h := Measure.pi_eval_preimage_null (fun _ : Fin 3 =>
      (volume : Measure UnitAddCircle)) (i := 0) (measure_singleton (y 0))
    apply measure_mono_null _ h
    intro x hx
    exact (AddCircle.measurableEquivIco 1 0).injective (Subtype.ext hx)
  · have : {x : T | xCoord x = t} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x,hx⟩
    rw [this, measure_empty]

/-- A measurable piece of any prescribed volume inside a measurable torus set. -/
theorem slice (B : Set T) (hB : MeasurableSet B) {d : ℝ} (hd : d ∈ Icc 0 (volume.real B)) :
    ∃ C : Set T, C ⊆ B ∧ MeasurableSet C ∧ volume.real C = d := by
  have h' : d ∈ Icc 0 ((volume.restrict B).real univ) := by
    rwa [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  obtain ⟨t, hlt, hle⟩ := quantile (volume.restrict B) xCoord measurable_xCoord
    zero_le_one xCoord_range h'
  have he : {x | xCoord x < t} =ᵐ[volume.restrict B] {x | xCoord x ≤ t} := by
    apply ae_restrict_of_ae
    filter_upwards [show ∀ᵐ x : T, xCoord x ≠ t by
      rw [ae_iff]
      simpa only [not_not] using xCoord_null t] with x hx
    exact ⟨fun h => LT.lt.le h, fun h => lt_of_le_of_ne h hx⟩
  rw [measureReal_congr he] at hlt
  have hm : MeasurableSet {x | xCoord x ≤ t} := measurableSet_le measurable_xCoord measurable_const
  refine ⟨_ ∩ B, inter_subset_right, hm.inter hB, ?_⟩
  rw [← measureReal_restrict_apply hm]
  exact le_antisymm hlt hle


/-- A sublevel set of exact mass. No assumption on the measure of any level set. -/
theorem sublevel (g : T → ℝ) (hg : Continuous g) {f : ℝ} (hf : f ∈ Icc 0 1) :
    ∃ (A : Set T) (t : ℝ), MeasurableSet A ∧ volume.real A = f ∧
      {x | g x < t} ⊆ A ∧ A ⊆ {x | g x ≤ t} := by
  obtain ⟨a, ha⟩ := (isCompact_range hg).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hg).bddAbove
  have h : ∀ x, g x ∈ Icc a b := fun x => ⟨ha (mem_range_self x), hb (mem_range_self x)⟩
  have hab := (h 0).1.trans (h 0).2
  obtain ⟨t, ht, ht'⟩ := quantile volume g hg.measurable hab h
    (f := f) (by rwa [probReal_univ])
  let L := {x | g x < t}
  let U := {x | g x ≤ t}
  have hL : MeasurableSet L := measurableSet_lt hg.measurable measurable_const
  have hU : MeasurableSet U := measurableSet_le hg.measurable measurable_const
  have hLU : L ⊆ U := fun x hx => (show g x < t from hx).le
  have hd : f - volume.real L ∈ Icc 0 (volume.real (U \ L)) := by
    rw [measureReal_sdiff hLU hL]
    exact ⟨sub_nonneg.mpr ht, sub_le_sub ht' le_rfl⟩
  obtain ⟨C, hC, hm, hvol⟩ := slice (U \ L) (hU.diff hL) hd
  refine ⟨L ∪ C, t, hL.union hm, ?_, subset_union_left, union_subset hLU ?_⟩
  · have hdisj : Disjoint L C := Set.disjoint_left.mpr fun _ hx hy => (hC hy).2 hx
    rw [measureReal_union hdisj hm, hvol, add_sub_cancel]
  · exact fun _ hx => (hC hx).1

end Milton.P3
