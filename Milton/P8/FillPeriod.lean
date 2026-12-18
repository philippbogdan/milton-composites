import Milton.P8.Endpoints
import Milton.P8.Filling

/-! Filling a prescribed lattice, starting from pure solid. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {L : Lattice d} {ι : Type} [Fintype ι]

theorem FillCells.fill_period (hfill : FillCells) (q : ι → Patch L)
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
            ∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0)) := by
  obtain ⟨c,hc⟩ := hfill (fullCell L) q hq (fun _ => subset_univ _) U hu hm
  refine ⟨c,hc.lattice,?_,?_,?_⟩
  · rw [hc.solid]
    ext x
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x,h⟩⟩
  · rw [hc.frac, fullCell_frac]
    rfl
  intro p D F z ht
  obtain ⟨y,hy,he,hs⟩ := hc.glue D (A := fun _ => F) (primal_const (fullCell L) p F)
    (fun _ => Filter.Eventually.of_forall fun _ _ => rfl) ht
  refine ⟨y,hy,?_,hs (Filter.Eventually.of_forall fun x h => (h (mem_univ x)).elim)⟩
  rw [he, energy_const, fullCell_frac, sub_mul, Finset.sum_mul]
  rfl

end Milton.P8
