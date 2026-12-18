import Milton.P8.Holes
import Milton.P8.CubicalFacts

/-!
# Inner approximations of open sets

A finite family of small open cubes with null boundaries covers all but
an arbitrarily small mass. Their closed union stays inside the given set.
-/

noncomputable section
namespace Milton.P8.Rim
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ENNReal

variable {d : ℕ} {L : Lattice d} {O : Set (X d)}

theorem region_frontier_null (q : Patch L) : volume (frontier q.region) = 0 := by
  apply measure_mono_null _ (volume_closedPatch_sdiff q)
  have h := closure_minimal (region_subset_closedPatch q) (isCompact_closedPatch q).isClosed
  intro x hx
  exact ⟨h hx.1,fun h => hx.2 (q.isOpen_region.interior_eq.symm ▸ h)⟩

theorem periodApprox (ho : IsOpen O) (hu : O ⊆ openPeriod L) {δ : ℝ} (hd : 0 < δ) :
    ∃ U K : Set (X d), IsOpen U ∧ IsCompact K ∧ U ⊆ K ∧ K ⊆ O ∧
      volume (frontier U) = 0 ∧
      (periodMeasure L).real O - (periodMeasure L).real U ≤ δ := by
  obtain ⟨a,ha,hs⟩ := pack_fine L O ho hu hd
  obtain ⟨n,q,_,hq,hdis,hcover⟩ := hs (a/2) (half_pos ha) (half_lt_self ha)
  refine ⟨⋃ i, (q i).region, ⋃ i, closedPatch (q i), isOpen_iUnion fun i =>
    (q i).isOpen_region, isCompact_iUnion fun i => isCompact_closedPatch (q i),
    iUnion_mono fun i => region_subset_closedPatch (q i), iUnion_subset hq,
    frontier_null_iUnion (fun i => region_frontier_null (q i)), ?_⟩
  rw [share_sum q hdis]
  linarith

theorem openApprox (ho : IsOpen O) (hu : O ⊆ openCube d) {δ : ℝ} (hd : 0 < δ) :
    ∃ U K : Set (X d), IsOpen U ∧ IsCompact K ∧ U ⊆ K ∧ K ⊆ O ∧
      volume (frontier U) = 0 ∧ volume.real O - volume.real U ≤ δ := by
  have hu' : O ⊆ openPeriod (standardLattice d) := by rwa [openPeriod_standard]
  obtain ⟨U,K,huo,hkc,huk,hko,hf,h⟩ := periodApprox ho hu' hd
  refine ⟨U,K,huo,hkc,huk,hko,hf,?_⟩
  have hv : volume.real (openPeriod (standardLattice d)) = 1 := by
    rw [openPeriod_standard,measureReal_def,volume_openCube,ENNReal.toReal_one]
  rwa [periodMeasureReal_apply_of_subset hu',
    periodMeasureReal_apply_of_subset (huk.trans (hko.trans hu')),hv,div_one,div_one] at h

end Milton.P8.Rim
