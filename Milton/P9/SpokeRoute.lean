import Milton.P9.Spoke

/-! First reserve the outer tips. After constructing the routes choose
one positive width small enough for every central gap. -/

noncomputable section
namespace Milton.P9.Spoke
open Milton.Elastic Milton.Elastic.Route Set

variable {d : ℕ} {κ ι : Type} {U : Set (X d)} {P S K : κ → Set (X d)}
variable {o : ι → X d} {i : ι → Fin d} {a b : ι → κ} {r w B : ℝ}

def label (a b : ι → κ) (q : ι × Bool) : κ := if q.2 then b q.1 else a q.1

theorem label_surjective (hn : ∀ k, ∃ j, k = a j ∨ k = b j) :
    Function.Surjective (label a b) := by
  intro k
  obtain ⟨j,rfl|rfl⟩ := hn k
  · exact ⟨(j,false),rfl⟩
  exact ⟨(j,true),rfl⟩

theorem tip_separation (hr : 0 < r) (i : ι → Fin d)
    (hp : Pairwise fun j k => Disjoint (Metric.ball (o j) r) (Metric.ball (o k) r))
    (q p : ι × Bool) (hne : q ≠ p) :
    tip (i q.1) (o q.1) q.2 (r/2) ∉ leg (i p.1) (o p.1) r p.2 := by
  rintro hx
  obtain ⟨j,u⟩ := q
  obtain ⟨k,v⟩ := p
  by_cases h : j = k
  · subst k
    have huv : u ≠ v := fun e => hne (by rw [e])
    apply height_conflict huv _ (leg_height hr hx)
    rw [height_tip]
    positivity
  exact disjoint_left.mp (hp h) (tip_mem_ball hr _ _ _) (leg_ball hr _ _ _ hx)

structure Frame (U : Set (X d)) (P S : κ → Set (X d)) (i : ι → Fin d) (o : ι → X d)
    (a b : ι → κ) (r : ℝ) (K : κ → Set (X d)) : Prop where
  pos : 0 < r
  inside : ∀ j, Metric.ball (o j) r ⊆ U
  free : ∀ j k, Disjoint (Metric.ball (o j) r) (S k)
  separated : Pairwise fun j k => Disjoint (Metric.ball (o j) r) (Metric.ball (o k) r)
  routes : ∀ k, IsCompact (K k) ∧ IsConnected (K k) ∧ P k ⊆ K k ∧ K k ⊆ U
  distinct : Pairwise fun k l => Disjoint (K k) (K l)
  protects : ∀ k l, k ≠ l → Disjoint (K k) (S l)
  tips : ∀ q : ι × Bool, tip (i q.1) (o q.1) q.2 (r/2) ∈ K (label a b q)
  legs : ∀ (q : ι × Bool) k, label a b q ≠ k → Disjoint (K k) (leg (i q.1) (o q.1) r q.2)

theorem Frame.center (h : Frame U P S i o a b r K) (hab : ∀ j, a j ≠ b j)
    (j : ι) (k : κ) : o j ∉ K k := by
  intro hx
  by_cases ha : a j = k
  · have hb : b j ≠ k := ha ▸ Ne.symm (hab j)
    exact disjoint_left.mp (h.legs (j,true) k hb) hx (left_mem_segment _ _ _)
  exact disjoint_left.mp (h.legs (j,false) k ha) hx (left_mem_segment _ _ _)

theorem frame_exists [Fintype κ] [Fintype ι] (hd : 3 ≤ d) (hu : IsOpen U) (hc : IsConnected U)
    (P S : κ → Set (X d)) (hp : ∀ k, (P k).Finite) (hi : ∀ k, P k ⊆ U)
    (hs : ∀ k, SegmentFamily (S k)) (hps : ∀ k, P k ⊆ S k)
    (hdj : ∀ k l, k ≠ l → Disjoint (P k) (S l))
    (i : ι → Fin d) (o : ι → X d) (ho : Function.Injective o)
    (hou : ∀ j, o j ∈ U) (hof : ∀ j k, o j ∉ S k)
    (a b : ι → κ) (hn : ∀ k, ∃ j, k = a j ∨ k = b j) :
    ∃ r K, Frame U P S i o a b r K := by
  have hop : IsOpen (U \ ⋃ k, S k) :=
    hu.sdiff (isCompact_iUnion fun k => (hs k).compact).isClosed
  have hmem (j) : o j ∈ U \ ⋃ k, S k :=
    ⟨hou j,fun h => by obtain ⟨k,hk⟩ := mem_iUnion.mp h; exact hof j k hk⟩
  obtain ⟨r,hr,he,hsep⟩ := separate_balls ho hop hmem
  have hsub (j) : Metric.ball (o j) r ⊆ U := (he j).trans sdiff_subset
  have hfree (j k) : Disjoint (Metric.ball (o j) r) (S k) :=
    disjoint_left.mpr fun _ hx hk => (he j hx).2 (mem_iUnion.mpr ⟨k,hk⟩)
  let v (q : ι × Bool) := tip (i q.1) (o q.1) q.2 (r/2)
  obtain ⟨K,hK,hKK,hKS,hv,hl⟩ := reserve_legs hd hu hc P S hp hi hs hps hdj
    (label a b) (fun q => o q.1) v (label_surjective hn)
    (fun q => hsub q.1 (tip_mem_ball hr _ _ _))
    (fun q k => (hfree q.1 k).mono_left (leg_ball hr _ _ _))
    (fun q p h => tip_separation hr i hsep q p (fun e => h (congrArg _ e)))
  exact ⟨r,K,hr,hsub,hfree,hsep,hK,hKK,hKS,hv,hl⟩

theorem Frame.width [Fintype κ] [Fintype ι] (h : Frame U P S i o a b r K)
    (hab : ∀ j, a j ≠ b j) (B : ℝ) (hB : 1 ≤ B) (W : ℝ) (hW : 0 < W) :
    ∃ w : ℝ, 0 < w ∧ w ≤ W ∧ 4*w ≤ r/2 ∧
      (∀ j, slab (i j) (o j) w B (-6) 6 ⊆ Metric.ball (o j) r) ∧
      ∀ j k, Disjoint (slab (i j) (o j) w B (-6) 6) (K k) := by
  have hop : IsOpen (⋃ k, K k)ᶜ :=
    (isCompact_iUnion fun k => (h.routes k).1).isClosed.isOpen_compl
  have hmem (j) : o j ∈ (⋃ k, K k)ᶜ := by
    intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact h.center hab j k hk
  obtain ⟨s,hs,he⟩ := small_balls (fun _ => hop) hmem
  let D := 6*B+1
  have hd : 0 < D := by unfold D; linarith
  have hm := lt_min hs h.pos
  let w := min W (min s r/(2*D))
  have hw : 0 < w := lt_min hW (by positivity)
  have hw' : w ≤ min s r/(2*D) := min_le_right _ _
  have hb := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hw'
  have hb₁ : D*w < s := by linarith [min_le_left s r]
  have hb₂ : D*w < r := by linarith [min_le_right s r]
  have hsmall : 4*w ≤ r/2 := by
    unfold D at hb
    linarith [min_le_right s r,mul_le_mul_of_nonneg_right hB hw.le]
  refine ⟨w,hw,min_le_left _ _,hsmall,fun j => slab_small hw hB hb₂ _ _,?_⟩
  intro j k
  rw [disjoint_left]
  intro x hx hk
  exact he j (slab_small hw hB hb₁ _ _ hx) (mem_iUnion.mpr ⟨k,hk⟩)

end Milton.P9.Spoke
