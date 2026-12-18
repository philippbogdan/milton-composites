import Milton.Common.Route

/-!
# Routing with attached legs

Reserve the whole leg from an endpoint to the eventual meeting point.
Only its outer endpoint goes into the list to be connected now.
Each route stays clear of every other group's complete leg.
-/

noncomputable section
namespace Milton.Elastic
open Set

variable {d : ℕ} {κ ρ : Type} {X' : Type}

theorem SegmentFamily.iUnion {ι : Type} {s : Set ι} (h : s.Finite)
    {A : ι → Set (X d)} (ha : ∀ i ∈ s, SegmentFamily (A i)) :
    SegmentFamily (⋃ i ∈ s, A i) := by
  induction s, h using Set.Finite.induction_on with
  | empty => simpa using (SegmentFamily.of_finite (finite_empty (α := X d)))
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (ha _ (mem_insert _ _)).union (ih fun j hj => ha _ (mem_insert_of_mem _ hj))

theorem SegmentFamily.segment (a b : X d) : SegmentFamily (segment ℝ a b) := by
  simpa only [iUnion_const] using SegmentFamily.of_iUnion (fun _ : Unit => a) (fun _ : Unit => b)

theorem SegmentFamily.compact {S : Set (X d)} (h : SegmentFamily S) : IsCompact S := by
  obtain ⟨n,a,b,rfl⟩ := h
  apply isCompact_iUnion
  intro j
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

namespace Route

def parts (A : ρ → Set X') (l : ρ → κ) (k : κ) := ⋃ j ∈ {j | l j = k}, A j

theorem mem_parts {A : ρ → Set X'} {l : ρ → κ} {k : κ} {x : X'} :
    x ∈ parts A l k ↔ ∃ j, l j = k ∧ x ∈ A j := by simp [parts]

theorem finite_parts [Fintype ρ] {A : ρ → Set X'} (ha : ∀ i, (A i).Finite)
    (l : ρ → κ) (k : κ) : (parts A l k).Finite :=
  (toFinite _).biUnion fun i _ => ha i

theorem compact_parts [Fintype ρ] {A : ρ → Set (X d)} (ha : ∀ i, IsCompact (A i))
    (l : ρ → κ) (k : κ) : IsCompact (parts A l k) :=
  isCompact_iUnion fun i => isCompact_iUnion fun _ => ha i

theorem connected_parts {A : ρ → Set (X d)} (ha : ∀ i, IsConnected (A i))
    {l : ρ → κ} {k : κ} {S : Set (X d)} (hs : IsConnected S)
    (hi : ∀ i, l i = k → (S ∩ A i).Nonempty) : IsConnected (S ∪ parts A l k) := by
  have h : IsPreconnected (S ∪ parts A l k) := by
    intro V W hv hw hc hn hn'
    have hS : S ⊆ V ∪ W := subset_union_left.trans hc
    have hleft (U D : Set (X d)) (hu : IsOpen U) (hd : IsOpen D)
        (hi' : S ∪ parts A l k ⊆ U ∪ D) (hx : (S ∩ U).Nonempty)
        (hy : ((S ∪ parts A l k) ∩ D).Nonempty) :
        ((S ∪ parts A l k) ∩ (U ∩ D)).Nonempty := by
      by_cases hz : (S ∩ D).Nonempty
      · exact (hs.2 _ _ hu hd (subset_union_left.trans hi') hx hz).mono
          (inter_subset_inter_left _ subset_union_left)
      obtain ⟨y,hy',hyD⟩ := hy
      obtain ⟨j,hj,hyj⟩ := mem_parts.mp (hy'.resolve_left fun h => hz ⟨y,h,hyD⟩)
      obtain ⟨z,hzS,hzj⟩ := hi j hj
      have hzU := (hi' (.inl hzS)).resolve_right fun h => hz ⟨z,hzS,h⟩
      have hsub : A j ⊆ S ∪ parts A l k := fun _ h => .inr (mem_parts.mpr ⟨j,hj,h⟩)
      exact ((ha j).2 U D hu hd (hsub.trans hi') ⟨z,hzj,hzU⟩ ⟨y,hyj,hyD⟩).mono
        (inter_subset_inter_left _ hsub)
    obtain ⟨z,hz⟩ := hs.1
    rcases hS hz with hz'|hz'
    · exact hleft V W hv hw hc ⟨z,hz,hz'⟩ hn'
    rw [inter_comm V W]
    exact hleft W V hw hv (by rw [union_comm W V]; exact hc) ⟨z,hz,hz'⟩ hn
  exact ⟨hs.1.mono subset_union_left,h⟩

variable [Fintype ρ] [Fintype κ]

theorem reserve_legs (hd : 3 ≤ d) {U : Set (X d)} (hu : IsOpen U) (hc : IsConnected U)
    (P S : κ → Set (X d)) (hp : ∀ k, (P k).Finite) (hi : ∀ k, P k ⊆ U)
    (hs : ∀ k, SegmentFamily (S k)) (hps : ∀ k, P k ⊆ S k)
    (hdj : ∀ k l, k ≠ l → Disjoint (P k) (S l))
    (l : ρ → κ) (o v : ρ → X d) (hn : Function.Surjective l)
    (hv : ∀ j, v j ∈ U)
    (hvs : ∀ j k, Disjoint (segment ℝ (o j) (v j)) (S k))
    (hdv : ∀ i j, l i ≠ l j → v i ∉ segment ℝ (o j) (v j)) :
    ∃ K : κ → Set (X d),
      (∀ k, IsCompact (K k) ∧ IsConnected (K k) ∧ P k ⊆ K k ∧ K k ⊆ U) ∧
      (Pairwise fun k r => Disjoint (K k) (K r)) ∧
      (∀ k r, k ≠ r → Disjoint (K k) (S r)) ∧
      (∀ j, v j ∈ K (l j)) ∧
      ∀ j k, l j ≠ k → Disjoint (K k) (segment ℝ (o j) (v j)) := by
  let L j := segment ℝ (o j) (v j)
  let P' k := P k ∪ parts (fun j => {v j}) l k
  let S' k := S k ∪ parts L l k
  have hf (k) : (P' k).Finite :=
    (hp k).union (finite_parts (fun j => finite_singleton (v j)) l k)
  have hn' (k) : (P' k).Nonempty := by
    obtain ⟨i,hi'⟩ := hn k
    exact ⟨v i,.inr (mem_parts.mpr ⟨i,hi',rfl⟩)⟩
  have hi' (k) : P' k ⊆ U := by
    rintro x (h|h)
    · exact hi k h
    obtain ⟨j,_,rfl⟩ := mem_parts.mp h
    exact hv _
  have hs' (k) : SegmentFamily (S' k) :=
    (hs k).union (SegmentFamily.iUnion (toFinite _) (fun _ _ => .segment _ _))
  have hps' (k) : P' k ⊆ S' k := by
    rintro x (h|h)
    · exact .inl (hps k h)
    obtain ⟨j,hj,rfl⟩ := mem_parts.mp h
    exact .inr (mem_parts.mpr ⟨j,hj,right_mem_segment _ _ _⟩)
  have hdj' (k r) (hkr : k ≠ r) : Disjoint (P' k) (S' r) := by
    rw [disjoint_left]
    rintro x (h|h) (g|g)
    · exact disjoint_left.mp (hdj _ _ hkr) h g
    · obtain ⟨j,_,hj⟩ := mem_parts.mp g
      exact disjoint_left.mp (hvs j k) hj (hps k h)
    · obtain ⟨j,_,rfl⟩ := mem_parts.mp h
      exact disjoint_left.mp (hvs j r) (right_mem_segment _ _ _) g
    obtain ⟨i,hi'',rfl⟩ := mem_parts.mp h
    obtain ⟨j,hj,g⟩ := mem_parts.mp g
    exact hdv i j (by rwa [hi'',hj]) g
  obtain ⟨K,hK,hkk,hks⟩ := route_compact hd hu hc P' S' hf hn' hi' hs' hps' hdj'
  refine ⟨K,fun k => ⟨(hK k).1,(hK k).2.1,subset_union_left.trans (hK k).2.2.1,
    (hK k).2.2.2⟩,hkk,fun k r hkr => (hks k r hkr).mono_right subset_union_left,?_,?_⟩
  · exact fun j => (hK _).2.2.1 (.inr (mem_parts.mpr ⟨j,rfl,rfl⟩))
  intro j k hne
  have he : segment ℝ (o j) (v j) ⊆ S' (l j) :=
    fun _ h => .inr (mem_parts.mpr ⟨j,rfl,h⟩)
  exact (hks k (l j) (Ne.symm hne)).mono_right he

theorem small_balls {E : Type} [MetricSpace E] {v : ρ → E} {T : ρ → Set E}
    (ht : ∀ i, IsOpen (T i)) (hv : ∀ i, v i ∈ T i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Metric.ball (v i) r ⊆ T i := by
  choose r hr h using fun i => Metric.isOpen_iff.mp (ht i) (v i) (hv i)
  obtain ⟨s,hs,hmin⟩ := ((finite_range r).insert (1:ℝ)).isCompact.exists_isLeast
    ⟨1,mem_insert _ _⟩
  refine ⟨s,?_,fun i => (Metric.ball_subset_ball (hmin
    (mem_insert_of_mem _ (mem_range_self i)))).trans (h i)⟩
  rcases hs with rfl|⟨i,rfl⟩
  · exact one_pos
  exact hr i

theorem separate_balls {E : Type} [MetricSpace E] {v : ρ → E}
    (hinj : Function.Injective v) {U : Set E} (hu : IsOpen U) (hv : ∀ i, v i ∈ U) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, Metric.ball (v i) r ⊆ U) ∧
      Pairwise fun i j => Disjoint (Metric.ball (v i) r) (Metric.ball (v j) r) := by
  let T (i : ρ) := U \ v '' ({i} : Set ρ)ᶜ
  have ht (i) : IsOpen (T i) := hu.sdiff ((toFinite _).image v).isClosed
  have hv' (i) : v i ∈ T i := by
    refine ⟨hv i,?_⟩
    rintro ⟨j,hj,he⟩
    exact hj (hinj he)
  obtain ⟨s,hs,h⟩ := small_balls ht hv'
  refine ⟨s/2,by positivity,fun i => ((Metric.ball_subset_ball
    (by linarith : s/2 ≤ s)).trans (h i)).trans sdiff_subset,?_⟩
  intro i j hij
  rw [disjoint_left]
  intro x hx hy
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp hy
  have hji : v j ∈ Metric.ball (v i) s := Metric.mem_ball.mpr (by
    rw [dist_comm] at hy'
    linarith [dist_triangle (v j) x (v i)])
  exact (h i hji).2 ⟨j,Ne.symm hij,rfl⟩

omit [Fintype κ] in
theorem attach {U : Set (X d)} (P S K : κ → Set (X d)) (L : ρ → Set (X d))
    (l : ρ → κ)
    (hk : ∀ k, IsCompact (K k) ∧ IsConnected (K k) ∧ P k ⊆ K k ∧ K k ⊆ U)
    (hkk : Pairwise fun k r => Disjoint (K k) (K r))
    (hks : ∀ k r, k ≠ r → Disjoint (K k) (S r))
    (hl : ∀ j, IsCompact (L j) ∧ IsConnected (L j) ∧ L j ⊆ U)
    (hi : ∀ j, (K (l j) ∩ L j).Nonempty)
    (hkl : ∀ j k, l j ≠ k → Disjoint (K k) (L j))
    (hll : ∀ i j, l i ≠ l j → Disjoint (L i) (L j))
    (hls : ∀ j k, Disjoint (L j) (S k)) :
    let T k := K k ∪ parts L l k
    (∀ k, IsCompact (T k) ∧ IsConnected (T k) ∧ P k ⊆ T k ∧ T k ⊆ U) ∧
      (Pairwise fun k r => Disjoint (T k) (T r)) ∧
      (∀ k r, k ≠ r → Disjoint (T k) (S r)) := by
  intro T
  constructor
  · intro k
    refine ⟨(hk k).1.union (compact_parts (fun j => (hl j).1) _ _),
      connected_parts (fun j => (hl j).2.1) (hk k).2.1 ?_,
      (hk k).2.2.1.trans subset_union_left,union_subset (hk k).2.2.2 ?_⟩
    · rintro j rfl
      exact hi j
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_parts.mp hx
    exact (hl j).2.2 hj
  constructor
  · intro k r hkr
    rw [disjoint_left]
    rintro x (h|h) (g|g)
    · exact disjoint_left.mp (hkk hkr) h g
    · obtain ⟨j,hj,hx⟩ := mem_parts.mp g
      exact disjoint_left.mp (hkl j k (by rw [hj]; exact Ne.symm hkr)) h hx
    · obtain ⟨i,hi',hx⟩ := mem_parts.mp h
      exact disjoint_left.mp (hkl i r (by rwa [hi'])) g hx
    obtain ⟨i,hi',hx⟩ := mem_parts.mp h
    obtain ⟨j,hj,hy⟩ := mem_parts.mp g
    exact disjoint_left.mp (hll i j (by rwa [hi',hj])) hx hy
  intro k r hkr
  rw [disjoint_left]
  rintro x (h|h) g
  · exact disjoint_left.mp (hks k r hkr) h g
  obtain ⟨i,_,hx⟩ := mem_parts.mp h
  exact disjoint_left.mp (hls i r) hx g

end Route
end Milton.Elastic
