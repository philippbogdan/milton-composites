import Milton.P8.Wrap

/-! The (d−1)-dimensional Hausdorff measure of a periodic cube boundary
is finite. We use the actual maximum norm from the model. Each face
is the Lipschitz image of a closed cube one dimension lower. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ENNReal NNReal
variable {d : ℕ} {L : Lattice d}

theorem finite_iUnion {E ι : Type*} [MeasurableSpace E] {μ : Measure E} [Fintype ι]
    (f : ι → Set E) (h : ∀ i, μ (f i) < ⊤) : μ (⋃ i, f i) < ⊤ := by
  apply lt_of_le_of_lt (measure_iUnion_le f)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => h i

theorem finite_image_place {s : Set (X d)} {a : ℝ} (q : Patch L) (ha : 0 ≤ a)
    (hs : Measure.hausdorffMeasure a s < ⊤) :
    Measure.hausdorffMeasure a (q.place '' s) < ⊤ := by
  have hl : LipschitzWith ‖q.side‖₊ q.place := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Patch.place,Patch.place,dist_add_left,dist_smul₀]
    exact le_rfl
  exact (hl.hausdorffMeasure_image_le ha _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.coe_ne_top) hs)

private def face (i : Fin (d+1)) (a : ℝ) (x : X d) : X (d+1) :=
  Fin.insertNth (α := fun _ => ℝ) i a x

private theorem face_finite (i : Fin (d+1)) (a : ℝ) :
    Measure.hausdorffMeasure (d : ℝ) (face i a '' closedCube d) < ⊤ := by
  have hl : LipschitzWith 1 (face i a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg,Fin.forall_iff_succAbove i]
    constructor
    · simp [face]
    · intro j
      simpa only [face,Fin.insertNth_apply_succAbove] using dist_le_pi_dist x y j
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  apply lt_of_le_of_lt (hl.hausdorffMeasure_image_le hd _)
  apply ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top)
  have he := hausdorffMeasure_pi_real (ι := Fin d)
  rw [Fintype.card_fin] at he
  rw [he]
  exact (isCompact_closedCube d).measure_lt_top

private theorem face_cover :
    closedCube (d+1) \ openCube (d+1) ⊆
      ⋃ i : Fin (d+1), (face i 0 '' closedCube d ∪ face i 1 '' closedCube d) := by
  intro x hx
  have hn := hx.2
  rw [mem_openCube] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have h0 : 0 ≤ x i := hx.1.1 i
  have h1 : x i ≤ 1 := hx.1.2 i
  have he : x i = 0 ∨ x i = 1 := by
    by_cases h : 0 < x i
    · exact Or.inr (h1.antisymm (hi h))
    · exact Or.inl ((le_of_not_gt h).antisymm h0)
  have hm : x ∈ face i (x i) '' closedCube d := by
    let y := Fin.removeNth (α := fun _ => ℝ) i x
    have hy : y ∈ closedCube d := ⟨fun j => hx.1.1 (i.succAbove j),
      fun j => hx.1.2 (i.succAbove j)⟩
    exact ⟨y,hy,by simp [face,y,Fin.insertNth_removeNth]⟩
  refine mem_iUnion.mpr ⟨i,?_⟩
  rcases he with h|h
  · exact Or.inl (by rwa [h] at hm)
  · exact Or.inr (by rwa [h] at hm)

theorem frontier_patch_finite (hd : dimOK d) (q : Patch L) :
    Measure.hausdorffMeasure ((d : ℝ) - 1) (frontier (closedPatch q)) < ⊤ := by
  cases d with
  | zero => unfold dimOK at hd; omega
  | succ d =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    have hs : frontier (closedPatch q) ⊆ q.place '' (closedCube (d+1) \ openCube (d+1)) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := (isCompact_closedPatch q).isClosed.frontier_subset hx
      exact ⟨z,⟨hz,fun ho => hx.2 (interior_maximal (region_subset_closedPatch q)
        q.isOpen_region (show q.place z ∈ q.region from ⟨z,ho,rfl⟩))⟩,rfl⟩
    apply lt_of_le_of_lt (measure_mono hs)
    apply finite_image_place _ (Nat.cast_nonneg d)
    apply lt_of_le_of_lt (measure_mono face_cover)
    exact finite_iUnion _ fun i => measure_union_lt_top (face_finite i 0) (face_finite i 1)

theorem finiteInterface_patch (hd : dimOK d) (c : Cell d) (q : Patch c.lattice)
    (hs : c.solid = wrap c.lattice ⁻¹' closedPatch q) : finiteInterface c := by
  rw [finiteInterface,hs]
  exact ⟨isClosed_wrap_patch q,(measure_mono
    (frontier_wrap_subset (isCompact_closedPatch q) (closedPatch_subset q))).trans_lt
    (frontier_patch_finite hd q)⟩

theorem Cubical.frontier_finite {U : Set (X d)} (hu : Cubical U) (hd : dimOK d) :
    Measure.hausdorffMeasure ((d : ℝ) - 1) (frontier U) < ⊤ := by
  have hc := hu.isCompact.isClosed
  obtain ⟨n,q,rfl,_⟩ := hu
  apply lt_of_le_of_lt _ (finite_iUnion _ (fun i => frontier_patch_finite hd (q i)))
  apply measure_mono
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc.frontier_subset hx)
  exact mem_iUnion.mpr ⟨i,subset_closure hi,fun hy =>
    hx.2 (interior_mono (subset_iUnion (fun j => closedPatch (q j)) i) hy)⟩

end Milton.P8
