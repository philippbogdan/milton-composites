import Milton.P8.PackGrid
import Milton.P8.Periodize

/-!
Periodized holes. Here the local extreme regions are only null
measurable. A null frontier is needed only for the joint closure.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {L : Lattice d} {c : Cell d} {ι : Type*}

attribute [local instance] period_probability

theorem periodMeasure_ac (L : Lattice d) : periodMeasure L ≪ volume := by
  rw [periodMeasure_eq_restrict]
  exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

theorem measureReal_sdiff_null {μ : Measure (X d)} {s t : Set (X d)}
    (hst : t ⊆ s) (hm : NullMeasurableSet t μ) (hs : μ s ≠ ⊤) :
    μ.real (s \ t) = μ.real s - μ.real t := by
  rw [measureReal_def, measure_sdiff hst hm ((measure_mono hst).trans_lt hs.lt_top).ne,
    ENNReal.toReal_sub_of_le (measure_mono hst) hs]
  rfl

theorem cubeFrac_eq {U : Set (X d)} (hu : U ⊆ openCube d)
    (hm : NullMeasurableSet U volume) : 1 - cubeFrac U = volume.real U := by
  have hfin : volume (openCube d) ≠ ⊤ := by simp [volume_openCube]
  rw [cubeFrac, measureReal_sdiff_null hu hm hfin,
    measureReal_def volume (openCube d), volume_openCube, ENNReal.toReal_one, sub_sub_cancel]

namespace Patch
variable (q : Patch L)

theorem coord_quasi : QuasiMeasurePreserving q.coord (periodMeasure L) volume := by
  refine ⟨q.continuous_coord.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s _ hs
  rw [q.measurableEmbedding_coord.map_apply]
  apply periodMeasure_ac
  have h : q.place '' s = q.coord ⁻¹' s :=
    congrFun (image_eq_preimage_of_inverse q.coord_place q.place_coord) s
  rw [← h, volume_place, hs, mul_zero]

theorem holes_mem_iff {x : X d} (hx : x ∈ openPeriod L) {U : Set (X d)}
    (hu : U ⊆ openCube d) : x ∈ q.holes U ↔ q.coord x ∈ U := by
  rw [holes, mem_ofPred_eq, wrap_eq_self hx]
  exact ⟨And.right, fun h => ⟨q.mem_region.mpr (hu h), h⟩⟩

theorem holes_ae {U : Set (X d)} (hu : U ⊆ openCube d) :
    q.holes U =ᵐ[periodMeasure L] q.coord ⁻¹' U := by
  filter_upwards [ae_mem_openPeriod L] with x hx
  exact q.holes_mem_iff hx hu

theorem holes_measurable {U : Set (X d)} (hu : U ⊆ openCube d)
    (hm : NullMeasurableSet U volume) :
    NullMeasurableSet (q.holes U) (periodMeasure L) :=
  (hm.preimage q.coord_quasi).congr (q.holes_ae hu).symm

theorem holes_periodic (U : Set (X d)) : periodic L (fun x => x ∈ q.holes U) := by
  intro n x
  simp only [holes, mem_ofPred_eq, wrap_add]

theorem holes_share {U : Set (X d)} (hu : U ⊆ openCube d)
    (hm : NullMeasurableSet U volume) :
    (periodMeasure L).real (q.holes U) = q.share * (1 - cubeFrac U) := by
  have h : q.place '' U = q.coord ⁻¹' U :=
    congrFun (image_eq_preimage_of_inverse q.coord_place q.place_coord) U
  have hsub : q.place '' U ⊆ openPeriod L :=
    (image_mono hu).trans q.region_subset
  rw [measureReal_congr (q.holes_ae hu), ← h,
    periodMeasureReal_apply_of_subset hsub, cubeFrac_eq hu hm, share_eq,
    measureReal_def volume (q.place '' U), volume_place, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg q.side_pos.le d)]
  rw [measureReal_def volume U]
  ring

theorem holes_regular {U : Set (X d)} (hu : U ⊆ openCube d)
    (hr : volume (frontier U) = 0) :
    periodMeasure L (frontier (q.holes U)) = 0 := by
  have hnull : ∀ᵐ x ∂periodMeasure L, q.coord x ∉ frontier U := by
    rw [ae_iff]; simp only [not_not]; exact q.coord_quasi.preimage_null hr
  have h' : ∀ᵐ x ∂periodMeasure L, x ∉ frontier (q.holes U) := by
    filter_upwards [ae_mem_openPeriod L, hnull] with x hx hn
    have he : q.holes U =ᶠ[𝓝 x] q.coord ⁻¹' U := by
      filter_upwards [(isOpen_openPeriod L).mem_nhds hx] with y hy
      exact q.holes_mem_iff hy hu
    intro h
    apply hn
    apply q.continuous_coord.frontier_preimage_subset U
    rw [frontier_eq_closure_inter_closure, mem_inter_iff,
      mem_closure_iff_frequently, mem_closure_iff_frequently] at h ⊢
    constructor
    · exact (h.1.and_eventually he.mem_iff).mono fun _ hh => hh.2.mp hh.1
    · exact (h.2.and_eventually he.mem_iff).mono fun _ hh => mt hh.2.mpr hh.1
  rw [ae_iff] at h'; simp only [not_not] at h'; exact h'

theorem holes_subset {q : Patch c.lattice} (h : q.region ⊆ c.solid) (U : Set (X d)) :
    q.holes U ⊆ c.solid := by
  rintro x ⟨hx,_⟩
  have hy := h hx
  obtain ⟨n, hn⟩ := wrap_translate c.lattice x
  rw [← hn] at hy
  exact Eq.mp (c.repeats n x) hy

theorem holes_disjoint {q q' : Patch L} (h : Disjoint q.region q'.region)
    (U U' : Set (X d)) : Disjoint (q.holes U) (q'.holes U') :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp h hx.1 hy.1

end Patch

theorem frontier_null_inter {μ : Measure (X d)} {s t : Set (X d)}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s ∩ t)) = 0 :=
  measure_mono_null ((frontier_inter_subset s t).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hs ht)

theorem frontier_null_union {μ : Measure (X d)} {s t : Set (X d)}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s ∪ t)) = 0 :=
  measure_mono_null ((frontier_union_subset s t).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hs ht)

theorem frontier_null_iUnion [Fintype ι] {μ : Measure (X d)} {s : ι → Set (X d)}
    (hs : ∀ i, μ (frontier (s i)) = 0) : μ (frontier (⋃ i, s i)) = 0 := by
  classical
  have h (t : Finset ι) : μ (frontier (⋃ i ∈ t, s i)) = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact frontier_null_union (hs i) ih
  simpa using h Finset.univ

theorem measureReal_iUnion_null [Fintype ι] {μ : Measure (X d)} [IsFiniteMeasure μ]
    {s : ι → Set (X d)} (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hm : ∀ i, NullMeasurableSet (s i) μ) :
    μ.real (⋃ i, s i) = ∑ i, μ.real (s i) := by
  rw [measureReal_def, measure_iUnion₀ (fun i j hij => (hd hij).aedisjoint) hm, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

end Milton.P8
