import Milton.P8.CubicalBoundary
import Milton.P8.ContactFromFramework
import Milton.P8.GlueFields

/-! Closing the solid after filling changes the cell on a null set. The
boundary of the exterior need only have finite interface, and new boundary
is confined to the finitely many cubical inserts. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped ENNReal
variable {d : ℕ} {L : Lattice d} {J : Type} [Fintype J]

theorem Patch.holes_eq_wrap {U : Set (X d)} (q : Patch L) (h : U ⊆ openCube d) :
    q.holes U = wrap L ⁻¹' (q.place '' U) := by
  ext x
  constructor
  · rintro ⟨_,hx⟩
    exact ⟨_,hx,q.place_coord _⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y,h hy,he⟩,by rw [← he,q.coord_place]; exact hy⟩

theorem Patch.holes_closed {U : Set (X d)} (q : Patch L) (h : Cubical U) :
    IsClosed (q.holes U) := by
  rw [q.holes_eq_wrap h.subset_openCube]
  exact isClosed_wrap (h.isCompact.image q.continuous_place)
    ((image_mono h.subset_openCube).trans q.region_subset)

theorem Patch.holes_finite {U : Set (X d)} (q : Patch L) (h : Cubical U) (hd : dimOK d) :
    Measure.hausdorffMeasure ((d : ℝ) - 1)
      (frontier (q.holes U) ∩ (L '' closedCube d)) < ⊤ := by
  rw [q.holes_eq_wrap h.subset_openCube]
  have ha : (0:ℝ) ≤ d - 1 := by
    have h1 : 1 ≤ d := by unfold dimOK at hd; omega
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  have hc := h.isCompact.image q.continuous_place
  have hs := (image_mono h.subset_openCube).trans q.region_subset
  apply lt_of_le_of_lt (measure_mono (frontier_wrap_subset hc hs))
  apply lt_of_le_of_lt _ (finite_image_place q ha (h.frontier_finite hd))
  apply measure_mono
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hc.isClosed.frontier_subset hx
  refine ⟨y,⟨subset_closure hy,fun hi => hx.2 ?_⟩,rfl⟩
  have hop : IsOpen (q.place '' interior U) := q.homeo.isOpenMap _ isOpen_interior
  exact interior_maximal (image_mono interior_subset) hop ⟨_,hi,rfl⟩

variable {c c' : Cell d} {q : J → Patch c.lattice} {U : J → Set (X d)}
  {p : Phase} {D W : Tensor d}

theorem Filling.closure_ae (h : Filling c q U c') (hc : IsClosed c.solid)
    (hu : ∀ j, Cubical (U j)) : closure c'.solid =ᵐ[c'.avg] c'.solid := by
  have hnull : c'.avg (frontier (⋃ j, (q j).holes (U j))) = 0 := by
    rw [Cell.avg,h.lattice]
    apply frontier_null_iUnion
    exact fun j => (q j).holes_regular (hu j).subset_openCube (hu j).regular
  have h₀ : ∀ᵐ x ∂c'.avg, x ∉ frontier (⋃ j, (q j).holes (U j)) :=
    ae_iff.mpr (by simpa using hnull)
  rw [h.solid]
  filter_upwards [h₀] with x hx
  refine ⟨fun hy => ⟨(closure_minimal sdiff_subset hc) hy,?_⟩, fun hy => subset_closure hy⟩
  intro hm
  apply hx
  refine ⟨subset_closure hm,fun hi => ?_⟩
  have hs : c.solid \ (⋃ j, (q j).holes (U j)) ⊆ (⋃ j, (q j).holes (U j))ᶜ :=
    fun _ hu => hu.2
  exact (closure_minimal (hs.trans (compl_subset_compl.mpr interior_subset))
    isOpen_interior.isClosed_compl hy) hi

private def closeCell (c : Cell d) : Cell d :=
  ⟨c.lattice,closure c.solid,isClosed_closure.measurableSet.nullMeasurableSet,
    per_closure c.repeats⟩

private theorem closeCell_response (ha : closure c'.solid =ᵐ[c'.avg] c'.solid)
    (hw : response c' p D W) : response (closeCell c') p D W := by
  refine ⟨hw.1,fun F => ?_⟩
  have hp : ∀ z, primal (closeCell c') p F z ↔ primal c' p F z :=
    fun _ => ⟨primal_of_lattice rfl,primal_of_lattice rfl⟩
  have he (z : Field d) : energy (closeCell c') D z = energy c' D z := by
    change (∫ x in closure c'.solid, quad D (z x) ∂c'.avg) = _
    rw [Measure.restrict_congr_set ha]
    rfl
  simp only [hp,he]
  exact hw.2 F

private theorem front_subset (h : Filling c q U c') (hu : ∀ j, Cubical (U j)) :
    frontier (closure c'.solid) ⊆ frontier c.solid ∪ ⋃ j, frontier ((q j).holes (U j)) := by
  apply frontier_closure_subset.trans
  rw [h.solid,sdiff_eq]
  have hs := frontier_inter_subset c.solid (⋃ j, (q j).holes (U j))ᶜ
  apply hs.trans
  apply union_subset_union inter_subset_left
  apply inter_subset_right.trans
  rw [frontier_compl]
  intro x hx
  have hc := isClosed_iUnion_of_finite (fun j => (q j).holes_closed (hu j))
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc.frontier_subset hx)
  exact mem_iUnion.mpr ⟨j,subset_closure hj,fun hi =>
    hx.2 (interior_mono (subset_iUnion (fun k => (q k).holes (U k)) j) hi)⟩

private theorem closeCell_finite (hd : dimOK d) (h : Filling c q U c') (hc : finiteInterface c)
    (hu : ∀ j, Cubical (U j)) : finiteInterface (closeCell c') := by
  refine ⟨isClosed_closure,?_⟩
  change Measure.hausdorffMeasure ((d:ℝ)-1)
    (frontier (closure c'.solid) ∩ (c'.lattice '' closedCube d)) < ⊤
  rw [h.lattice]
  apply lt_of_le_of_lt _ (measure_union_lt_top hc.2
    (finite_iUnion _ fun j => (q j).holes_finite (hu j) hd))
  apply measure_mono
  intro x hx
  rcases front_subset h hu hx.1 with h₁|h₂
  · exact Or.inl ⟨h₁,hx.2⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    exact Or.inr (mem_iUnion.mpr ⟨j,hj,hx.2⟩)

theorem Filling.finish (hd : dimOK d) (h : Filling c q U c')
    (hc : p = .void → finiteInterface c) (hu : ∀ j, Cubical (U j))
    (hw : response c' p D W) :
    ∃ c₀ : Cell d, c₀.frac = c'.frac ∧ response c₀ p D W ∧
      (p = .void → finiteInterface c₀) := by
  by_cases hp : p = .void
  · have ha := h.closure_ae (hc hp).1 hu
    exact ⟨closeCell c', measureReal_congr ha, closeCell_response ha hw,
      fun _ => closeCell_finite hd h (hc hp) hu⟩
  · exact ⟨c',rfl,hw,fun he => (hp he).elim⟩

end Milton.P8
