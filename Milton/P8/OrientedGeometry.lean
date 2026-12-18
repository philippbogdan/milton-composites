import Milton.Companion.P8.Insertion
import Milton.P8.CubicalFacts
import Milton.P8.Wrap
import Milton.P8.Gluing

/-! Geometry of a finite pattern repeated inside an arbitrarily oriented
physical period. The closed cube faces belong to the solid. -/

noncomputable section
namespace Milton.P8.Insertion
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {L : Lattice d} {c : Cell d} {U : Set (X d)}
  {ι : Type} [Fintype ι]

/-- On the closed period a wrapped interior patch has just its original
copy. In particular no face representatives are extreme. -/
theorem holes_closed (q : Patch L) (hu : U ⊆ openCube d)
    {x : X d} (hx : x ∈ insertClosed L) : x ∈ q.holes U ↔ x ∈ q.place '' U := by
  constructor
  · intro h
    have ho := wrap_interior_closed_period hx (q.region_subset h.1)
    exact ⟨q.coord x,(q.holes_mem_iff ho hu).mp h,q.place_coord x⟩
  · rintro ⟨y,hy,rfl⟩
    have ho := q.region_subset (show q.place y ∈ q.region from ⟨y,hu hy,rfl⟩)
    rw [q.holes_mem_iff ho hu,q.coord_place]
    exact hy

private theorem geometry_of_family (b : ι → X d) (s : ι → ℝ) (W : ι → Set (X d))
    (he : ∀ i, W i = (fun x => b i + s i • x) '' closedCube d)
    (hp : ∀ i, 0 < s i ∧ W i ⊆ insertDomain c.lattice)
    (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (hs : ∀ x ∈ insertClosed c.lattice, x ∈ c.solid ↔ x ∉ ⋃ i, W i) :
    insertGeometry c := by
  let σ := (Fintype.equivFin ι).symm
  refine ⟨_,fun i => b (σ i),fun i => s (σ i),?_⟩
  change (∀ i, 0 < s (σ i) ∧
    (fun x => b (σ i) + s (σ i) • x) '' closedCube d ⊆ insertDomain c.lattice) ∧
    Pairwise (fun i j => Disjoint
      ((fun x => b (σ i) + s (σ i) • x) '' closedCube d)
      ((fun x => b (σ j) + s (σ j) • x) '' closedCube d)) ∧
    ∀ x ∈ insertClosed c.lattice, x ∈ c.solid ↔
      x ∉ ⋃ i, (fun y => b (σ i) + s (σ i) • y) '' closedCube d
  simp only [← he]
  refine ⟨fun i => hp _,fun _ _ hij => hd (σ.injective.ne hij),?_⟩
  have heq : (⋃ i, W (σ i)) = ⋃ i, W i := by
    ext x
    rw [mem_iUnion,mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩, fun ⟨i,h⟩ => ⟨σ.symm i,by simpa using h⟩⟩
  rw [heq]
  exact hs

theorem patterned_geometry {q : ι → Patch c.lattice} {U : ι → Set (X d)}
    (hq : Pairwise fun i j => Disjoint (q i).region (q j).region)
    (hu : ∀ i, Cubical (U i)) (hs : c.solid = (⋃ i, (q i).holes (U i))ᶜ) :
    insertGeometry c := by
  have hinside (i : ι) := (hu i).subset_openCube
  unfold Cubical at hu
  choose n r he hdis using hu
  let I := Σ i : ι, Fin (n i)
  let W := fun ij : I => (q ij.1).place '' closedPatch (r ij.1 ij.2)
  have hw (i : ι) (j : Fin (n i)) : W ⟨i,j⟩ ⊆ (q i).region := by
    apply image_mono
    apply Subset.trans _ (hinside i)
    rw [he i]
    exact subset_iUnion (fun j => closedPatch (r i j)) j
  apply geometry_of_family (fun a : I => (q a.1).place (r a.1 a.2).base)
    (fun a => (q a.1).side * (r a.1 a.2).side) W
  · rintro ⟨i,j⟩
    simp only [W,closedPatch,image_image,Patch.place,smul_add,add_assoc,mul_smul]
  · rintro ⟨i,j⟩
    exact ⟨mul_pos (q i).side_pos (r i j).side_pos,(hw i j).trans (q i).region_subset⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ hne
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := fun h => hne (by rw [h])
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
      have h' := congrArg (q i).coord hxy
      rw [Patch.coord_place,Patch.coord_place] at h'
      exact disjoint_left.mp (hdis i hjl) hx (h' ▸ hy)
    · exact (hq hik).mono (hw i j) (hw k l)
  · intro x hx
    rw [hs,mem_compl_iff]
    apply not_congr
    rw [mem_iUnion,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy,rfl⟩ := (holes_closed (q i) (hinside i) hx).mp hi
      rw [he i] at hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact ⟨⟨i,j⟩,y,hj,rfl⟩
    · rintro ⟨⟨i,j⟩,y,hy,hxy⟩
      exact ⟨i,(holes_closed (q i) (hinside i) hx).mpr
        ⟨y,by rw [he i]; exact mem_iUnion.mpr ⟨j,hy⟩,hxy⟩⟩

theorem repeated_geometry {q : ι → Patch c.lattice}
    (hq : Pairwise fun i j => Disjoint (q i).region (q j).region)
    (hu : Cubical U) (hs : c.solid = (⋃ i, (q i).holes U)ᶜ) :
    insertGeometry c :=
  patterned_geometry (U := fun _ => U) hq (fun _ => hu) hs

end Milton.P8.Insertion
