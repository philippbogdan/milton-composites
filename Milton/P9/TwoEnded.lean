import Milton.P9.SpokeRoute

/-!
# Two-ended routing in an open chamber

Attach each end slab to its own route along its reserved half segment.
Distinct centers lie in disjoint neighborhoods. At a given center the
two attachments have opposite signed heights bounded away from zero.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Elastic.Route Spoke Set

theorem route_spokes {d : ℕ} (hd : 3 ≤ d) {κ ι : Type} [Fintype κ] [Fintype ι]
    {U : Set (X d)} (hu : IsOpen U) (hc : IsConnected U)
    (P S : κ → Set (X d)) (hp : ∀ k, (P k).Finite) (hi : ∀ k, P k ⊆ U)
    (hs : ∀ k, SegmentFamily (S k)) (hps : ∀ k, P k ⊆ S k)
    (hdj : ∀ k l, k ≠ l → Disjoint (P k) (S l))
    (i : ι → Fin d) (o : ι → X d) (ho : Function.Injective o)
    (hou : ∀ j, o j ∈ U) (hof : ∀ j k, o j ∉ S k)
    (a b : ι → κ) (hab : ∀ j, a j ≠ b j) (hn : ∀ k, ∃ j, k = a j ∨ k = b j)
    (B : ℝ) (hB : 1 ≤ B) (W : ℝ) (hW : 0 < W) :
    ∃ (w : ℝ) (K : κ → Set (X d)), 0 < w ∧ w ≤ W ∧
      (∀ j, slab (i j) (o j) w B (-6) 6 ⊆ U) ∧
      (∀ j k, Disjoint (slab (i j) (o j) w B (-6) 6) (S k)) ∧
      (Pairwise fun j j' => Disjoint (slab (i j) (o j) w B (-6) 6)
        (slab (i j') (o j') w B (-6) 6)) ∧
      (∀ k, IsCompact (K k) ∧ IsConnected (K k) ∧ P k ⊆ K k ∧ K k ⊆ U) ∧
      (Pairwise fun k l => Disjoint (K k) (K l)) ∧
      (∀ k l, k ≠ l → Disjoint (K k) (S l)) ∧
      (∀ j, slab (i j) (o j) w B (-6) (-3) ⊆ K (a j)) ∧
      (∀ j, slab (i j) (o j) w B 3 6 ⊆ K (b j)) ∧
      ∀ j k, ∀ x ∈ K k, x ∈ slab (i j) (o j) w B (-6) 6 →
        (a j = k ∧ x (i j) - o j (i j) ≤ -w) ∨ (b j = k ∧ w ≤ x (i j) - o j (i j)) := by
  obtain ⟨r,A,h⟩ := frame_exists hd hu hc P S hp hi hs hps hdj i o ho hou hof a b hn
  obtain ⟨w,hw,hw',hr,hsb,hsa⟩ := h.width hab B hB W hW
  let L (q : ι × Bool) := piece (i q.1) (o q.1) r w B q.2
  let K k := A k ∪ parts L (label a b) k
  have hb (q : ι × Bool) : L q ⊆ Metric.ball (o q.1) r :=
    (piece_subset hw hr _ _ _ _).trans
      (union_subset (leg_ball h.pos _ _ _) (hsb q.1))
  have hp' (q) : IsCompact (L q) ∧ IsConnected (L q) ∧ L q ⊆ U :=
    ⟨piece_compact ..,piece_connected hw hB _ _ _ _,(hb q).trans (h.inside q.1)⟩
  have hj (q) : (A (label a b q) ∩ L q).Nonempty := ⟨_,h.tips q,tip_piece ..⟩
  have ha (q k) (hne : label a b q ≠ k) : Disjoint (A k) (L q) :=
    (disjoint_union_right.mpr ⟨h.legs q k hne,(hsa q.1 k).symm⟩).mono_right
      (piece_subset hw hr _ _ _ _)
  have hl (q p) (hne : label a b q ≠ label a b p) : Disjoint (L q) (L p) := by
    obtain ⟨j,u⟩ := q
    obtain ⟨k,v⟩ := p
    by_cases he : j = k
    · subst k
      have hne' : u ≠ v := fun e => hne (by rw [e])
      rw [disjoint_left]
      intro x hx hy
      exact height_conflict hne' (hw.trans_le (piece_height hw hr hx))
        (hw.le.trans (piece_height hw hr hy))
    exact (h.separated he).mono (hb _) (hb _)
  obtain ⟨hK,hKK,hKS⟩ := attach P S A L (label a b) h.routes h.distinct h.protects
    hp' hj ha hl (fun q k => (h.free q.1 k).mono_left (hb q))
  refine ⟨w,K,hw,hw',fun j => (hsb j).trans (h.inside j),
    fun j k => (h.free j k).mono_left (hsb j),
    fun j k hjk => (h.separated hjk).mono (hsb j) (hsb k),hK,hKK,hKS,?_,?_,?_⟩
  · exact fun j _ hx => .inr (mem_parts.mpr ⟨(j,false),rfl,.inr hx⟩)
  · exact fun j _ hx => .inr (mem_parts.mpr ⟨(j,true),rfl,.inr hx⟩)
  rintro j k x (hx|hx) hx'
  · exact (disjoint_left.mp (hsa j k) hx' hx).elim
  obtain ⟨⟨p,u⟩,he,hx⟩ := mem_parts.mp hx
  have hje : j = p := by
    by_contra hne
    exact disjoint_left.mp (h.separated hne) (hsb j hx') (hb (p,u) hx)
  subst p
  have hheight : w ≤ height (i j) (o j) u x := piece_height hw hr hx
  cases u
  · exact .inl ⟨he,by simp [height] at hheight; linarith⟩
  exact .inr ⟨he,hheight⟩

end Milton.P9
