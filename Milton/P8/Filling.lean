import Milton.P8.Patch

/-!
Aggregate data after a finite family of local tests has been inserted.
The modified solid is fixed before either the phase or loading is chosen.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {ι : Type} [Fintype ι]

structure Filling (c : Cell d) (q : ι → Patch c.lattice) (U : ι → Set (X d))
    (c' : Cell d) : Prop where
  lattice : c'.lattice = c.lattice
  solid : c'.solid = c.solid \ ⋃ i, (q i).holes (U i)
  frac : c'.frac = c.frac - ∑ i, (q i).share * (1 - cubeFrac (U i))
  regular : c.avg (frontier c.solid) = 0 → (∀ i, volume (frontier (U i)) = 0) →
    c'.avg (frontier c'.solid) = 0
  glue : ∀ {p : Phase} (D : Tensor d) {F : V d} {z : Field d}
    {A : ι → V d} {t : ι → Field d},
    primal c p F z →
    (∀ i, ∀ᵐ x ∂c.avg, x ∈ (q i).region → z x = A i) →
    (∀ i, localTest p (A i) (t i)) →
    ∃ y, primal c' p F y ∧
      energy c' D y = energy c D z - (∑ i, (q i).share * quad D (A i)) +
        ∑ i, (q i).share * cubeCost (U i) D (t i) ∧
      ((∀ᵐ x ∂c.avg, x ∉ c.solid → z x = 0) →
        (∀ i, ∀ᵐ x ∂volume, x ∈ U i → t i x = 0) →
        ∀ᵐ x ∂c'.avg, x ∉ c'.solid → y x = 0)

/-- Existence of such a filling on any lattice and for any base solid. -/
def FillCells : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (c : Cell d) (q : ι → Patch c.lattice),
    Pairwise (fun i j => Disjoint (q i).region (q j).region) →
    (∀ i, (q i).region ⊆ c.solid) →
    ∀ U : ι → Set (X d), (∀ i, U i ⊆ openCube d) →
      (∀ i, NullMeasurableSet (U i) volume) →
      ∃ c', Filling c q U c'

end Milton.P8
