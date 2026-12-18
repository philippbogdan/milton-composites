import Milton.P8.Cubical
import Milton.P8.PatchMeasure

/-! Compactness, regular boundary and volume of the trimmed inserts. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {L : Lattice d} {U : Set (X d)}

theorem openPeriod_standard (d : ℕ) : openPeriod (standardLattice d) = openCube d := by
  ext x
  exact mem_openPeriod

theorem isCompact_closedPatch (q : Patch L) : IsCompact (closedPatch q) :=
  (isCompact_closedCube _).image q.continuous_place

theorem closedPatch_subset (q : Patch L) : closedPatch q ⊆ openPeriod L := by
  rintro _ ⟨x,hx,rfl⟩
  exact q.inside x hx

theorem region_subset_closedPatch (q : Patch L) : q.region ⊆ closedPatch q :=
  image_mono (openCube_subset d)

theorem volume_closedPatch (q : Patch L) : volume (closedPatch q) = ENNReal.ofReal (q.side ^ d) := by
  rw [closedPatch,q.volume_place,volume_closedCube,mul_one]

theorem volume_closedPatch_sdiff (q : Patch L) : volume (closedPatch q \ q.region) = 0 := by
  rw [measure_sdiff (region_subset_closedPatch q) q.isOpen_region.measurableSet.nullMeasurableSet
    (by simp [q.volume_region]),volume_closedPatch,q.volume_region,tsub_self]

theorem Cubical.isCompact (hu : Cubical U) : IsCompact U := by
  obtain ⟨n,q,rfl,_⟩ := hu
  exact isCompact_iUnion fun i => isCompact_closedPatch (q i)

theorem Cubical.subset_openCube (hu : Cubical U) : U ⊆ openCube d := by
  obtain ⟨n,q,rfl,_⟩ := hu
  rw [← openPeriod_standard d]
  exact iUnion_subset fun i => closedPatch_subset (q i)

theorem Cubical.regular (hu : Cubical U) : volume (frontier U) = 0 := by
  have hc := hu.isCompact.isClosed
  obtain ⟨n,q,rfl,_⟩ := hu
  apply measure_mono_null _ (measure_iUnion_null (fun i => volume_closedPatch_sdiff (q i)))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc.frontier_subset hx)
  refine mem_iUnion.mpr ⟨i,hi,fun hr => hx.2 ?_⟩
  have hs : (q i).region ⊆ ⋃ j, closedPatch (q j) :=
    (region_subset_closedPatch _).trans (subset_iUnion (fun j => closedPatch (q j)) i)
  exact interior_maximal hs (q i).isOpen_region hr

theorem volume_closedUnion {n : ℕ} (q : Fin n → Patch (standardLattice d))
    (h : Pairwise fun i j => Disjoint (closedPatch (q i)) (closedPatch (q j))) :
    volume.real (⋃ i, closedPatch (q i)) = ∑ i, (q i).share := by
  rw [measureReal_iUnion_fintype h (fun i => (isCompact_closedPatch (q i)).measurableSet)
    (fun i => (isCompact_closedPatch (q i)).measure_lt_top.ne)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def,volume_closedPatch,ENNReal.toReal_ofReal (pow_nonneg (q i).side_pos.le _),
    Patch.share_eq,openPeriod_standard,measureReal_def,volume_openCube,ENNReal.toReal_one,div_one]

end Milton.P8
