import Milton.P8.GlueFields
import Milton.P8.Dual

/-!
Exact energy of a finite insertion. The old and new integrands differ
only on the patches, so no regularity of the exterior solid is needed.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter

variable {d : ℕ} {c c' : Cell d} {p : Phase} {F : V d} {z y : Field d}
variable {ι : Type} [Fintype ι] {q : ι → Patch c.lattice} {U : ι → Set (X d)}
  {A : ι → V d} {t : ι → Field d}

omit [Fintype ι] in
theorem integral_patch_old (D : Tensor d) (hsub : ∀ i, (q i).region ⊆ c.solid)
    (ha : ∀ i, ∀ᵐ x ∂c.avg, x ∈ (q i).region → z x = A i) (i : ι) :
    (∫ x in (q i).region, c.solid.indicator (fun x => quad D (z x)) x ∂c.avg) =
      (q i).share * quad D (A i) := by
  calc
    _ = ∫ _ in (q i).region, quad D (A i) ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (q i).isOpen_region.measurableSet,
        ae_restrict_of_ae (ha i)] with x hx hax
      rw [indicator_of_mem (hsub i hx), hax hx]
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl

omit [Fintype ι] in
theorem integral_patch_new (D : Tensor d)
    (hq : Pairwise (fun i j => Disjoint (q i).region (q j).region))
    (hsub : ∀ i, (q i).region ⊆ c.solid)
    (hu : ∀ i, U i ⊆ openCube d) (hm : ∀ i, NullMeasurableSet (U i) volume)
    (hs : c'.solid = c.solid \ ⋃ i, (q i).holes (U i))
    (hg : glued c q z t y) (i : ι) :
    (∫ x in (q i).region, c'.solid.indicator (fun x => quad D (y x)) x ∂c.avg) =
      (q i).share * cubeCost (U i) D (t i) := by
  let S := openCube d \ U i
  have hS : NullMeasurableSet S (volume.restrict (openCube d)) :=
    (((isOpen_openCube d).measurableSet.nullMeasurableSet).diff (hm i)).mono_ac
      Measure.absolutelyContinuous_restrict
  let τ := S.indicator (fun x => quad D (t i x))
  calc
    _ = ∫ x in (q i).region, τ ((q i).coord x) ∂periodMeasure c.lattice := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (q i).isOpen_region.measurableSet,
        ae_restrict_of_ae hg] with x hx hgy
      have hx' := (q i).mem_region.mp hx
      have he : x ∈ c'.solid ↔ (q i).coord x ∈ S := by
        rw [hs, Set.mem_sdiff, holes_at_patch hq hu hx]
        exact ⟨fun h => ⟨hx', h.2⟩, fun h => ⟨hsub i hx,h.2⟩⟩
      unfold τ
      by_cases h : x ∈ c'.solid
      · rw [indicator_of_mem h, indicator_of_mem (he.mp h), hgy.1 i hx]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt he.mpr h)]
    _ = _ := by
      rw [integral_patch_comp, smul_eq_mul]
      unfold τ
      rw [integral_indicator₀ hS, Measure.restrict_restrict_of_subset
        (show S ⊆ openCube d from sdiff_subset)]
      rfl

theorem glued.energy_eq (hg : glued c q z t y) (D : Tensor d)
    (hq : Pairwise (fun i j => Disjoint (q i).region (q j).region))
    (hsub : ∀ i, (q i).region ⊆ c.solid)
    (hu : ∀ i, U i ⊆ openCube d) (hm : ∀ i, NullMeasurableSet (U i) volume)
    (hl : c'.lattice = c.lattice)
    (hs : c'.solid = c.solid \ ⋃ i, (q i).holes (U i))
    (ha : ∀ i, ∀ᵐ x ∂c.avg, x ∈ (q i).region → z x = A i)
    (hz : primal c p F z) (hy : primal c p F y) :
    energy c' D y = energy c D z - (∑ i, (q i).share * quad D (A i)) +
      ∑ i, (q i).share * cubeCost (U i) D (t i) := by
  let old := c.solid.indicator (fun x => quad D (z x))
  let new := c'.solid.indicator (fun x => quad D (y x))
  have hm' : NullMeasurableSet c'.solid c.avg := by
    rw [Cell.avg, ← hl]
    exact c'.measurable
  have ho : Integrable old c.avg :=
    (integrable_quad D (primal_atMean hz).2.1).indicator₀ c.measurable
  have hn : Integrable new c.avg :=
    (integrable_quad D (primal_atMean hy).2.1).indicator₀ hm'
  have he : ∀ᵐ x ∂c.avg, x ∉ (⋃ i, (q i).region) → new x - old x = 0 := by
    filter_upwards [hg,ae_mem_openPeriod c.lattice] with x hx ho'
    intro hout
    have ho'' : ∀ i, x ∉ (q i).region := fun i h => hout (mem_iUnion.mpr ⟨i,h⟩)
    have hc : x ∈ c'.solid ↔ x ∈ c.solid := by
      rw [hs, Set.mem_sdiff, and_iff_left (holes_outside hu ho' ho'')]
    unfold old new
    by_cases h : x ∈ c'.solid
    · rw [indicator_of_mem h, indicator_of_mem (hc.mp h), hx.2 ho'', sub_self]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hc.mpr h), sub_self]
  have hdiff : energy c' D y - energy c D z =
      ∑ i, ((q i).share * cubeCost (U i) D (t i) - (q i).share * quad D (A i)) := by
    calc
      _ = (∫ x, new x ∂c.avg) - ∫ x, old x ∂c.avg := by
        unfold new old energy
        rw [integral_indicator₀ hm', integral_indicator₀ (μ := c.avg) c.measurable,
          show c'.avg = c.avg from congrArg periodMeasure hl]
      _ = ∫ x in ⋃ i, (q i).region, new x - old x ∂c.avg := by
        rw [setIntegral_eq_integral_of_ae_compl_eq_zero he, integral_sub hn ho]
      _ = _ := by
        rw [integral_iUnion_fintype (f := fun x => new x - old x) (fun i => (q i).isOpen_region.measurableSet)
          hq (fun _ => (hn.sub ho).integrableOn)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub hn.integrableOn ho.integrableOn]
        exact congrArg₂ (· - ·) (integral_patch_new D hq hsub hu hm hs hg i)
          (integral_patch_old D hsub ha i)
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

end Milton.P8
