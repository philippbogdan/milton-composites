import Milton.Defs.P7
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Gauge

/-!
# The perforated region is a single inclusion

A separation of the open shell would extend across any finite number of
its cavities. Enlarge a cavity a little and assign it to the side that
contains the enlarged boundary. The two chosen shell points stay apart.
But their chord meets only finitely many cavities, giving a contradiction.
-/

noncomputable section
namespace Milton.P7

open Set Metric Filter
open scoped Topology

private theorem frontier_center {K : Set Plane} (hc : Convex ℝ K) (hn : K ∈ 𝓝 0)
    (hb : Bornology.IsBounded K) : IsPreconnected (frontier K) := by
  have hr : 1 < Module.rank ℝ Plane :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Plane, finrank_euclideanSpace])
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : Plane)).isConnected.isPreconnected
  have hz : ∀ x ∈ ({0} : Set Plane)ᶜ, 0 < gauge K x :=
    fun _ hx => (gauge_pos (absorbent_nhds_zero hn)
      ((NormedSpace.isVonNBounded_iff ℝ).mpr hb)).mpr hx
  let f : Plane → Plane := fun x => (gauge K x)⁻¹ • x
  have hf : ContinuousOn f ({0} : Set Plane)ᶜ :=
    ((continuous_gauge hc hn).continuousOn.inv₀ fun x hx => (hz x hx).ne').smul
      continuousOn_id
  have he : f '' ({0} : Set Plane)ᶜ = frontier K := by
    ext x
    rw [← gauge_eq_one_iff_mem_frontier hc hn]
    constructor
    · rintro ⟨y, hy, rfl⟩
      dsimp [f]
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr (hz y hy).le), smul_eq_mul,
        inv_mul_cancel₀ (hz y hy).ne']
    · intro hx
      have hxn : x ≠ 0 := by
        intro h
        rw [h, gauge_zero] at hx
        exact zero_ne_one hx
      exact ⟨x, hxn, by simp [f, hx]⟩
  rw [← he]
  exact hp.image f hf

private theorem frontier_convex {K : Set Plane} (hc : Convex ℝ K) (hn : (interior K).Nonempty)
    (hk : IsCompact K) : IsPreconnected (frontier K) := by
  obtain ⟨x, hx⟩ := hn
  let t := Homeomorph.addLeft x
  rw [← t.isPreconnected_preimage, t.preimage_frontier]
  apply frontier_center
  · intro a ha b hb α β hα hβ h
    change x + a ∈ K at ha
    change x + b ∈ K at hb
    have hm := hc ha hb hα hβ h
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, h, one_smul] at hm
    exact hm
  · rw [← mem_interior_iff_mem_nhds, ← t.preimage_interior]
    change x + 0 ∈ interior K
    simpa using hx
  · exact (t.isCompact_preimage.mpr hk).isBounded

/-- A compact part of the open body encounters only finitely many cavities. -/
private theorem finite_meets {O S : Set Plane} {K : ℕ → Set Plane}
    (hl : ∀ x ∈ O, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ {i | ¬ Disjoint V (K i)}.Finite)
    (hs : IsCompact S) (hso : S ⊆ O) : {i | ¬ Disjoint S (K i)}.Finite := by
  apply hs.induction_on (p := fun A => {i | ¬ Disjoint A (K i)}.Finite)
  · simp
  · intro s t h ht
    exact ht.subset fun _ hi hd => hi (hd.mono_left h)
  · intro s t h₁ h₂
    apply (h₁.union h₂).subset
    intro i hi
    obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hi
    rcases hx with hx | hx
    · exact Or.inl (Set.not_disjoint_iff.mpr ⟨x, hx, hx'⟩)
    · exact Or.inr (Set.not_disjoint_iff.mpr ⟨x, hx, hx'⟩)
  · intro x hx
    obtain ⟨V, ho, hv, hf⟩ := hl x (hso hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv), hf⟩

private theorem restore_open {O : Set Plane} {K : ℕ → Set Plane} (hO : IsOpen O)
    (hk : ∀ i, IsClosed (K i) ∧ Convex ℝ (K i) ∧ (interior (K i)).Nonempty ∧ K i ⊆ O)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hl : ∀ x ∈ O, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ {i | ¬ Disjoint V (K i)}.Finite)
    (ho : IsOpen (O \ ⋃ i, K i)) (i : ℕ) : IsOpen ((O \ ⋃ j, K j) ∪ K i) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hx with hx | hx
  · exact ⟨_, subset_union_left, ho, hx⟩
  obtain ⟨V, hV, hv, hf⟩ := hl x ((hk i).2.2.2 hx)
  let F := {j | ¬ Disjoint V (K j)} \ {i}
  have hc : IsClosed (⋃ j ∈ F, K j) :=
    (show F.Finite from hf.sdiff).isClosed_biUnion fun j _ => (hk j).1
  refine ⟨(O ∩ V) \ (⋃ j ∈ F, K j), ?_, (hO.inter hV).sdiff hc, ?_⟩
  · rintro y ⟨⟨hy, hy'⟩, he⟩
    by_cases hi : y ∈ K i
    · exact Or.inr hi
    left
    refine ⟨hy, ?_⟩
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    exact he (mem_iUnion₂.mpr ⟨j, ⟨Set.not_disjoint_iff.mpr ⟨y, hy', hj⟩, hne⟩, hj⟩)
  · refine ⟨⟨(hk i).2.2.2 hx, hv⟩, ?_⟩
    intro hm
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp hm
    exact (hd j i hj.2).notMem_of_mem_left hj' hx

private def Separate (S : Set Plane) (x y : Plane) : Prop :=
  ∃ u v : Set Plane, IsOpen u ∧ IsOpen v ∧ Disjoint u v ∧ x ∈ u ∧ y ∈ v ∧ S ⊆ u ∪ v

private theorem Separate.mono {S T : Set Plane} {x y : Plane}
    (h : Separate T x y) (hst : S ⊆ T) : Separate S x y := by
  obtain ⟨u, v, hu, hv, hd, hx, hy, hT⟩ := h
  exact ⟨u, v, hu, hv, hd, hx, hy, hst.trans hT⟩

private theorem Separate.symm {S : Set Plane} {x y : Plane}
    (h : Separate S x y) : Separate S y x := by
  obtain ⟨u, v, hu, hv, hd, hx, hy, hS⟩ := h
  exact ⟨v, u, hv, hu, hd.symm, hy, hx, by rwa [union_comm]⟩

private theorem restore_left {S D K u v : Set Plane} {x y : Plane}
    (hu : IsOpen u) (hv : IsOpen v) (hd : Disjoint u v)
    (hx : x ∈ u) (hy : y ∈ v) (hs : S ⊆ u ∪ v)
    (hc : IsClosed D) (hk : K ⊆ interior D) (hy' : y ∉ D) (hf : frontier D ⊆ u) :
    Separate (S ∪ K) x y := by
  refine ⟨u ∪ interior D, v \ D, hu.union isOpen_interior, hv.sdiff hc, ?_, Or.inl hx,
    ⟨hy, hy'⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro z (hz | hz) ⟨hz', hn⟩
    · exact hd.notMem_of_mem_left hz hz'
    · exact hn (interior_subset hz)
  · intro z hz
    rcases hz with hz | hz
    · by_cases hm : z ∈ D
      · by_cases hi : z ∈ interior D
        · exact Or.inl (Or.inr hi)
        · exact Or.inl (Or.inl (hf (by rw [hc.frontier_eq] ; exact ⟨hm, hi⟩)))
      · rcases hs hz with he | he
        · exact Or.inl (Or.inl he)
        · exact Or.inr ⟨he, hm⟩
    · exact Or.inl (Or.inr (hk hz))

private theorem Separate.restore {S D K : Set Plane} {x y : Plane}
    (h : Separate S x y) (hc : IsClosed D) (hk : K ⊆ interior D)
    (hx' : x ∉ D) (hy' : y ∉ D) (hf : frontier D ⊆ S) (hp : IsPreconnected (frontier D)) :
    Separate (S ∪ K) x y := by
  obtain ⟨u, v, hu, hv, hd, hx, hy, hs⟩ := h
  rcases hp.subset_or_subset hu hv hd (hf.trans hs) with he | he
  · exact restore_left hu hv hd hx hy hs hc hk hy' he
  · exact (restore_left hv hu hd.symm hy hx (by rw [union_comm] ; exact hs) hc hk hx' he).symm

private theorem Separate.restore_finite {S : Set Plane} {K : ℕ → Set Plane} {x y : Plane}
    (h : Separate S x y)
    (he : ∀ i, ∃ D : Set Plane, IsClosed D ∧ K i ⊆ interior D ∧ x ∉ D ∧ y ∉ D ∧
      frontier D ⊆ S ∧ IsPreconnected (frontier D))
    {F : Set ℕ} (hf : F.Finite) : Separate (S ∪ ⋃ i ∈ F, K i) x y := by
  induction F, hf using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert i t _ _ ih =>
    obtain ⟨D, hc, hk, hx, hy, hs, hp⟩ := he i
    apply (ih.restore hc hk hx hy (hs.trans subset_union_left) hp).mono
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp hz
    rcases hj with rfl | hj
    · exact Or.inr hj'
    · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hj'⟩))

theorem shell_path_connected {O : Set Plane} {K : ℕ → Set Plane}
    (hO : IsOpen O) (hC : Convex ℝ O) (hB : Bornology.IsBounded O)
    (hk : ∀ i, IsClosed (K i) ∧ Convex ℝ (K i) ∧ (interior (K i)).Nonempty ∧ K i ⊆ O)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hl : ∀ x ∈ O, ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ {i | ¬ Disjoint V (K i)}.Finite)
    (ho : IsOpen (O \ ⋃ i, K i)) (hn : (O \ ⋃ i, K i).Nonempty) :
    IsPathConnected (O \ ⋃ i, K i) := by
  let S := O \ ⋃ i, K i
  refine ho.isConnected_iff_isPathConnected.mp ⟨hn, ?_⟩
  intro u v hu hv hs hx hy
  obtain ⟨x, hxs, hxu⟩ := hx
  obtain ⟨y, hys, hyv⟩ := hy
  by_contra hn'
  have hsep : Separate S x y := by
    refine ⟨S ∩ u, S ∩ v, ho.inter hu, ho.inter hv, ?_, ⟨hxs, hxu⟩, ⟨hys, hyv⟩, ?_⟩
    · exact Set.disjoint_left.mpr fun z hz hz' => hn' ⟨z, hz.1, hz.2, hz'.2⟩
    · intro z hz
      rcases hs hz with ha | hb
      · exact Or.inl ⟨hz, ha⟩
      · exact Or.inr ⟨hz, hb⟩
  have he : ∀ i, ∃ D : Set Plane, IsClosed D ∧ K i ⊆ interior D ∧ x ∉ D ∧ y ∉ D ∧
      frontier D ⊆ S ∧ IsPreconnected (frontier D) := by
    intro i
    obtain ⟨hi, hc, hne, hiO⟩ := hk i
    have hki := Metric.isCompact_of_isClosed_isBounded hi (hB.subset hiO)
    have hopen : IsOpen ((S ∪ K i) \ {x, y}) :=
      (restore_open hO hk hd hl ho i).sdiff ((Set.finite_singleton y).insert x).isClosed
    have hsub : K i ⊆ (S ∪ K i) \ {x, y} := by
      intro z hz
      refine ⟨Or.inr hz, ?_⟩
      rintro (rfl | rfl)
      · exact hxs.2 (mem_iUnion.mpr ⟨i, hz⟩)
      · exact hys.2 (mem_iUnion.mpr ⟨i, hz⟩)
    obtain ⟨r, hr, hD⟩ := hki.exists_cthickening_subset_open hopen hsub
    have hinside : K i ⊆ interior (cthickening r (K i)) :=
      (self_subset_thickening hr _).trans (thickening_subset_interior_cthickening _ _)
    refine ⟨cthickening r (K i), isClosed_cthickening, hinside,
      fun hx => (hD hx).2 (by simp), fun hy => (hD hy).2 (by simp), ?_,
      frontier_convex (hc.cthickening r) (hne.mono (interior_subset.trans hinside))
        hki.cthickening⟩
    intro z hz
    have hm := (hD (isClosed_cthickening.frontier_subset hz)).1
    exact hm.resolve_right fun hz' => hz.2 (hinside hz')
  have hseg : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hsegO := hC.segment_subset hxs.1 hys.1
  have hfin := finite_meets hl hseg hsegO
  obtain ⟨a, b, ha, hb, hab, hx, hy, hcov⟩ := hsep.restore_finite he hfin
  have cover : segment ℝ x y ⊆ a ∪ b := by
    intro z hz
    apply hcov
    by_cases hz' : z ∈ ⋃ i, K i
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
      exact Or.inr (mem_iUnion₂.mpr ⟨j, Set.not_disjoint_iff.mpr ⟨z, hz, hj⟩, hj⟩)
    · exact Or.inl ⟨hsegO hz, hz'⟩
  have hx' := (convex_segment x y (𝕜 := ℝ)).isPreconnected.subset_left_of_subset_union
    ha hb hab cover ⟨x, left_mem_segment ℝ x y, hx⟩
  exact hab.notMem_of_mem_left (hx' (right_mem_segment ℝ x y)) hy

end Milton.P7
