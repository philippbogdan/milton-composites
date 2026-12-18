import Milton.P8.CubicalFacts
import Milton.P8.Holes
import Milton.P8.GlueFields
import Milton.P8.Filling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
For each fixed period point away from the moving interfaces at a given
parameter, membership in the modified solid is locally constant there.
Dominated convergence therefore gives continuity of each fixed trial
energy. Taking the infimum gives upper semicontinuity of the reading,
without assuming an attaining trial or ellipticity of the reading.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ} {p : Phase} {D : Tensor d}
variable {α : Type} [MetricSpace α] {J : Type} [Fintype J]

private theorem moving_hole {L : Lattice d} (q : α → Patch L) {U : Set (X d)}
    (hb : Continuous (fun y => (q y).base)) (hs : Continuous (fun y => (q y).side))
    (hu : Cubical U) (x : α) (z : X d) (hz : z ∈ openPeriod L)
    (hn : (q x).coord z ∉ frontier U) :
    ∀ᶠ y in 𝓝 x, z ∈ (q y).holes U ↔ z ∈ (q x).holes U := by
  have hc : Continuous (fun y => (q y).coord z) :=
    (hs.inv₀ (fun y => (q y).side_pos.ne')).smul (continuous_const.sub hb)
  simp only [Patch.holes_mem_iff _ hz hu.subset_openCube]
  by_cases h : (q x).coord z ∈ U
  · have hi : (q x).coord z ∈ interior U := by
      by_contra H
      exact hn ⟨subset_closure h, H⟩
    filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem hi)] with y hy
    exact iff_of_true (interior_subset hy) h
  · have ho : (q x).coord z ∈ Uᶜ := h
    filter_upwards [hc.continuousAt.eventually
      (hu.isCompact.isClosed.isOpen_compl.eventually_mem ho)] with y hy
    exact iff_of_false hy h

private theorem moving_solid (c : Cell d) (q : α → J → Patch c.lattice) (U : J → Set (X d))
    (C : α → Cell d)
    (hb : ∀ j, Continuous (fun x => (q x j).base))
    (hs : ∀ j, Continuous (fun x => (q x j).side))
    (hu : ∀ j, Cubical (U j)) (hf : ∀ x, Filling c (q x) U (C x)) (x : α) :
    ∀ᵐ z ∂c.avg, ∀ᶠ y in 𝓝 x, z ∈ (C y).solid ↔ z ∈ (C x).solid := by
  have hn : ∀ᵐ z ∂c.avg, ∀ j, (q x j).coord z ∉ frontier (U j) := by
    refine eventually_all.mpr fun j => ?_
    rw [ae_iff]
    simp only [not_not]
    exact (q x j).coord_quasi.preimage_null (hu j).regular
  filter_upwards [ae_mem_openPeriod c.lattice, hn] with z hz h
  have he : ∀ᶠ y in 𝓝 x, ∀ j, z ∈ (q y j).holes (U j) ↔ z ∈ (q x j).holes (U j) :=
    eventually_all.mpr fun j => moving_hole (fun y => q y j) (hb j) (hs j) (hu j) x z hz (h j)
  filter_upwards [he] with y hy
  simp only [(hf y).solid, (hf x).solid, Set.mem_sdiff, mem_iUnion, hy]

/-- Keeping any single admissible trial gives a continuous cost. -/
theorem moving_energy (c : Cell d) (q : α → J → Patch c.lattice) (U : J → Set (X d))
    (C : α → Cell d)
    (hb : ∀ j, Continuous (fun x => (q x j).base))
    (hs : ∀ j, Continuous (fun x => (q x j).side))
    (hu : ∀ j, Cubical (U j)) (hf : ∀ x, Filling c (q x) U (C x))
    (x : α) {z : Field d} (hz : MemLp z 2 c.avg) :
    Tendsto (fun y => energy (C y) D z) (𝓝 x) (𝓝 (energy (C x) D z)) := by
  let f := fun t => quad D (z t)
  let g := fun y => (C y).solid.indicator f
  have hi : Integrable f c.avg := integrable_inner hz (memLp_clm hz D)
  have hm : ∀ y, NullMeasurableSet (C y).solid c.avg := by
    intro y
    rw [Cell.avg, ← (hf y).lattice]
    exact (C y).measurable
  have he : ∀ y, energy (C y) D z = ∫ t, g y t ∂c.avg := by
    intro y
    unfold energy g f
    rw [integral_indicator₀ (hm y), show (C y).avg = c.avg from
      congrArg periodMeasure (hf y).lattice]
  have hlim : ∀ᵐ t ∂c.avg, Tendsto (fun y => g y t) (𝓝 x) (𝓝 (g x t)) := by
    filter_upwards [moving_solid c q U C hb hs hu hf x] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with y hy
    by_cases h : t ∈ (C x).solid
    · exact (indicator_of_mem h f).trans (indicator_of_mem (hy.mpr h) f).symm
    · exact (indicator_of_notMem h f).trans (indicator_of_notMem (mt hy.mp h) f).symm
  simp only [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    (Eventually.of_forall fun y => (hi.indicator₀ (hm y)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun t => ?_) hi.norm hlim
  by_cases h : t ∈ (C y).solid <;> simp [g,h]

/-- A strict upper inequality persists as the closed cubic inserts move.
The lattice, the exterior cell and the shapes in reference coordinates
stay fixed. The primal spaces for both choices of extreme phase depend
only on the lattice. -/
theorem moving_upper (c : Cell d) (q : α → J → Patch c.lattice) (U : J → Set (X d))
    (C : α → Cell d) (W : α → Tensor d)
    (hb : ∀ j, Continuous (fun x => (q x j).base))
    (hs : ∀ j, Continuous (fun x => (q x j).side))
    (hu : ∀ j, Cubical (U j)) (hf : ∀ x, Filling c (q x) U (C x))
    (hw : ∀ x, response (C x) p D (W x)) :
    ∀ F x r, quad (W x) F < r → ∀ᶠ y in 𝓝 x, quad (W y) F < r := by
  intro F x r hr
  obtain ⟨_, ⟨z,hz,rfl⟩, _, hi⟩ := ((hw x).2 F).exists_between hr
  have hz' := primal_of_lattice (hf x).lattice.symm hz
  have hc := moving_energy (D := D) c q U C hb hs hu hf x (primal_atMean hz').2.1
  filter_upwards [hc.eventually (Iio_mem_nhds hi)] with y hy
  exact lt_of_le_of_lt (((hw y).2 F).1
    ⟨z,primal_of_lattice (hf y).lattice hz',rfl⟩) hy

end Milton.P8
