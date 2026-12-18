import Milton.P8.Holes
import Milton.P8.Filling

/-!
Gluing on one lattice. The exterior field need only be constant a.e.
on each patch separately. The interior fields may be different.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter

variable {d : ℕ} {c c' : Cell d} {p : Phase} {F : V d} {z y : Field d}
variable {ι : Type} [Fintype ι] {q : ι → Patch c.lattice} {U : ι → Set (X d)}
  {A : ι → V d} {t : ι → Field d}

theorem primal_of_lattice (h : c'.lattice = c.lattice) (hz : primal c p F z) :
    primal c' p F z := by
  cases c with
  | mk L s m r =>
    cases c' with
    | mk L' s' m' r' =>
      change L' = L at h
      subst L'
      cases p <;> exact hz

theorem primal_zero_sum (g : ι → Field d) (hg : ∀ i, primal c p 0 (g i)) :
    primal c p 0 (∑ i, g i) := by
  classical
  suffices ∀ s : Finset ι, primal c p 0 (∑ i ∈ s, g i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact primal_const c p 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [add_zero] using primal_add (hg i) ih

def glued (c : Cell d) (q : ι → Patch c.lattice) (z : Field d)
    (t : ι → Field d) (y : Field d) : Prop :=
  ∀ᵐ x ∂c.avg, (∀ i, x ∈ (q i).region → y x = t i ((q i).coord x)) ∧
    ((∀ i, x ∉ (q i).region) → y x = z x)

theorem glue_fields
    (hq : Pairwise (fun i j => Disjoint (q i).region (q j).region))
    (hz : primal c p F z)
    (ha : ∀ i, ∀ᵐ x ∂c.avg, x ∈ (q i).region → z x = A i)
    (ht : ∀ i, localTest p (A i) (t i)) :
    ∃ y, primal c p F y ∧ glued c q z t y := by
  classical
  choose g hg hpoint using fun i => primal_patch (c := c) (q i) (ht i)
  refine ⟨z + ∑ i, g i, ?_, ?_⟩
  · simpa only [add_zero] using primal_add hz (primal_zero_sum g hg)
  unfold glued
  filter_upwards [ae_mem_openPeriod c.lattice, ae_all_iff.mpr ha] with x hx hax
  rw [Pi.add_apply, Finset.sum_apply]
  constructor
  · intro i hi
    rw [hax i hi, Finset.sum_eq_single i, (hpoint i x hx).1 hi, add_sub_cancel]
    · intro j _ hji
      exact (hpoint j x hx).2 (disjoint_left.mp (hq hji.symm) hi)
    · simp
  · intro h
    rw [Finset.sum_eq_zero fun i _ => (hpoint i x hx).2 (h i), add_zero]

omit [Fintype ι] in
theorem holes_at_patch
    (hq : Pairwise (fun i j => Disjoint (q i).region (q j).region))
    (hu : ∀ i, U i ⊆ openCube d) {x : X d} {i : ι} (hi : x ∈ (q i).region) :
    x ∈ (⋃ j, (q j).holes (U j)) ↔ (q i).coord x ∈ U i := by
  have hx := (q i).region_subset hi
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hc := ((q j).holes_mem_iff hx (hu j)).mp hj
    have : i = j := by
      by_contra hne
      exact disjoint_left.mp (hq hne) hi ((q j).mem_region.mpr (hu j hc))
    subst j
    exact hc
  · exact fun h => mem_iUnion.mpr ⟨i, ((q i).holes_mem_iff hx (hu i)).mpr h⟩

omit [Fintype ι] in
theorem holes_outside (hu : ∀ i, U i ⊆ openCube d) {x : X d}
    (hx : x ∈ openPeriod c.lattice) (h : ∀ i, x ∉ (q i).region) :
    x ∉ (⋃ i, (q i).holes (U i)) := by
  intro he
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact h i ((q i).mem_region.mpr (hu i (((q i).holes_mem_iff hx (hu i)).mp hi)))

theorem glued.support (hg : glued c q z t y)
    (hsub : ∀ i, (q i).region ⊆ c.solid)
    (hu : ∀ i, U i ⊆ openCube d)
    (hl : c'.lattice = c.lattice)
    (hs : c'.solid = c.solid \ ⋃ i, (q i).holes (U i))
    (hz : ∀ᵐ x ∂c.avg, x ∉ c.solid → z x = 0)
    (ht : ∀ i, ∀ᵐ x ∂volume, x ∈ U i → t i x = 0) :
    ∀ᵐ x ∂c'.avg, x ∉ c'.solid → y x = 0 := by
  rw [show c'.avg = c.avg from congrArg periodMeasure hl, hs]
  have ht' : ∀ i, ∀ᵐ x ∂c.avg, (q i).coord x ∈ U i → t i ((q i).coord x) = 0 :=
    fun i => (q i).coord_quasi.ae (ht i)
  filter_upwards [hg, hz, ae_all_iff.mpr ht', ae_mem_openPeriod c.lattice] with x hx hzx htx hox
  intro h
  by_cases hholes : x ∈ ⋃ i, (q i).holes (U i)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hholes
    have hc := ((q i).holes_mem_iff hox (hu i)).mp hi
    exact (hx.1 i ((q i).mem_region.mpr (hu i hc))).trans (htx i hc)
  · have hn : x ∉ c.solid := fun hs => h ⟨hs,hholes⟩
    have hext : ∀ i, x ∉ (q i).region := by
      intro i hi
      exact hn (hsub i hi)
    exact (hx.2 hext).trans (hzx hn)

end Milton.P8
