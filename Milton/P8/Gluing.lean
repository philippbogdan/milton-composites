import Milton.P8.GlueEnergy
import Milton.P8.FillPeriod

/-! Finite insertion theorem on any fixed lattice. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

attribute [local instance] period_probability

theorem fill_cells : FillCells := by
  intro d ι _ c q hq hsub U hu hm
  let H := fun i => (q i).holes (U i)
  have hmeas : ∀ i, NullMeasurableSet (H i) c.avg :=
    fun i => (q i).holes_measurable (hu i) (hm i)
  have hmeas' := NullMeasurableSet.iUnion hmeas
  have hrep : periodic c.lattice (fun x => x ∈ c.solid \ ⋃ i, H i) := by
    intro n x
    apply propext
    simp only [Set.mem_sdiff, c.repeats n x, mem_iUnion, H, Patch.holes_periodic _ _ n x]
  let c' : Cell d := ⟨c.lattice, c.solid \ ⋃ i, H i, c.measurable.diff hmeas',hrep⟩
  refine ⟨c', rfl,rfl,?_,?_,?_⟩
  · have hd : Pairwise (fun i j => Disjoint (H i) (H j)) :=
      fun _ _ hij => Patch.holes_disjoint (hq hij) _ _
    have hsub' : (⋃ i, H i) ⊆ c.solid :=
      iUnion_subset fun i => Patch.holes_subset (hsub i) _
    change c.avg.real (c.solid \ ⋃ i, H i) = c.avg.real c.solid - _
    rw [measureReal_sdiff_null hsub' hmeas' (measure_ne_top _ _),
      measureReal_iUnion_null hd hmeas]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
      (q i).holes_share (hu i) (hm i))
  · intro hr hu'
    change c.avg (frontier (c.solid \ ⋃ i, H i)) = 0
    rw [sdiff_eq]
    apply frontier_null_inter hr
    rw [frontier_compl]
    exact frontier_null_iUnion fun i => (q i).holes_regular (hu i) (hu' i)
  · intro p D F z A t hz ha ht
    obtain ⟨y,hy,hg⟩ := glue_fields hq hz ha ht
    exact ⟨y,primal_of_lattice rfl hy,hg.energy_eq D hq hsub hu hm rfl rfl ha hz hy,
      hg.support hsub hu rfl rfl⟩


variable {d : ℕ} {L : Lattice d} {ι : Type} [Fintype ι]

theorem fill_period (q : ι → Patch L)
    (hq : Pairwise (fun i j => Disjoint (q i).region (q j).region))
    (U : ι → Set (X d)) (hu : ∀ i, U i ⊆ openCube d)
    (hm : ∀ i, NullMeasurableSet (U i) volume) :
    ∃ c : Cell d, c.lattice = L ∧ c.solid = (⋃ i, (q i).holes (U i))ᶜ ∧
      c.frac = 1 - ∑ i, (q i).share * (1 - cubeFrac (U i)) ∧
      (∀ (p : Phase) (D : Tensor d) (F : V d) (z : ι → Field d),
        (∀ i, localTest p F (z i)) →
        ∃ y, primal c p F y ∧
          energy c D y = (1 - ∑ i, (q i).share) * quad D F +
            ∑ i, (q i).share * cubeCost (U i) D (z i) ∧
          ((∀ i, ∀ᵐ x ∂volume, x ∈ U i → z i x = 0) →
            ∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0)) :=
  fill_cells.fill_period q hq U hu hm

end Milton.P8
