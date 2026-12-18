import Milton.Defs.Elastic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Finite routing in an open chamber

For each group, protect all other groups' designated segments and the
routes built so far. In any open ball a connection between two available
points requires just one bend. Indeed the bends which force a crossing lie
in finitely many affine planes. Connectedness propagates this local
construction through the chamber.
-/

noncomputable section
namespace Milton.Elastic
open Set

variable {d : ℕ} {S T U : Set (X d)} {x y : X d}

def SegmentFamily {d : ℕ} (S : Set (X d)) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → X d), S = ⋃ j, segment ℝ (a j) (b j)

theorem SegmentFamily.of_iUnion {ι : Type} [Fintype ι] (a b : ι → X d) :
    SegmentFamily (⋃ j, segment ℝ (a j) (b j)) := by
  let e := Fintype.equivFin ι
  refine ⟨_,a ∘ e.symm,b ∘ e.symm,?_⟩
  ext z
  rw [mem_iUnion, mem_iUnion]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,by simpa using h⟩,fun ⟨i,h⟩ => ⟨e.symm i,h⟩⟩

theorem SegmentFamily.of_finite (h : S.Finite) : SegmentFamily S := by
  let : Fintype S := h.fintype
  have he : S = ⋃ j : S, segment ℝ j.val j.val := by
    ext z
    simp only [segment_same, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩,fun ⟨j,hj⟩ => hj.symm ▸ j.property⟩
  rw [he]
  exact .of_iUnion _ _

theorem SegmentFamily.union (h : SegmentFamily S) (h' : SegmentFamily T) :
    SegmentFamily (S ∪ T) := by
  obtain ⟨n,a,b,rfl⟩ := h
  obtain ⟨m,c,e,rfl⟩ := h'
  have he : (⋃ i, segment ℝ (a i) (b i)) ∪ (⋃ j, segment ℝ (c j) (e j)) =
      ⋃ k : Fin n ⊕ Fin m, segment ℝ (Sum.elim a c k) (Sum.elim b e k) := by
    ext z
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (⟨i,h⟩|⟨j,h⟩)
      · exact ⟨.inl i,h⟩
      exact ⟨.inr j,h⟩
    rintro ⟨(i|j),h⟩
    · exact .inl ⟨i,h⟩
    exact .inr ⟨j,h⟩
  rw [he]
  exact .of_iUnion _ _

private inductive Cover : Set (X d) → Prop
  | empty : Cover ∅
  | seg (a b : X d) : Cover (segment ℝ a b)
  | union {A B : Set (X d)} : Cover A → Cover B → Cover (A ∪ B)

private theorem cover_union {ι : Type} (s : Set ι) (hs : s.Finite)
    (f : ι → Set (X d)) (h : ∀ i ∈ s, Cover (f i)) :
    Cover (⋃ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (Cover.empty (d := d))
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact .union (h i (mem_insert _ _)) (ih fun j hj => h j (mem_insert_of_mem _ hj))

private theorem SegmentFamily.cover (h : SegmentFamily S) : Cover S := by
  obtain ⟨n,a,b,rfl⟩ := h
  simpa using cover_union (univ : Set (Fin n)) finite_univ
    (fun j => segment ℝ (a j) (b j)) fun _ _ => .seg _ _

private theorem Cover.compact (h : Cover S) : IsCompact S := by
  induction h with
  | empty => exact isCompact_empty
  | seg a b =>
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  | union _ _ ha hb => exact ha.union hb

private def plane (x a b : X d) : Submodule ℝ (X d) :=
  Submodule.span ℝ {a-x,b-x}

private theorem plane_avoid (hd : 3 ≤ d) (x a b : X d) (hu : IsOpen U)
    (hn : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, z - x ∉ plane x a b := by
  let L := plane x a b
  have hL : Module.finrank ℝ L ≤ 2 := by
    classical
    let s : Finset (X d) := {a-x,b-x}
    have hs : Submodule.span ℝ (s : Set (X d)) = L := by simp [L,plane,s]
    rw [← hs]
    refine (finrank_span_le_card (s : Set (X d))).trans ?_
    have h := Finset.card_insert_le (a-x) ({b-x} : Finset (X d))
    simpa [s] using h
  have hproper : L ≠ ⊤ := by
    intro he
    rw [he, finrank_top] at hL
    simp [X] at hL
    omega
  let P := (fun z => z - x) ⁻¹' (L : Set (X d))
  have hP : IsClosed P := L.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  refine ⟨U \ P, sdiff_subset, hu.sdiff hP, ?_,fun z hz => hz.2⟩
  by_contra h
  have hsub : U ⊆ P := by
    intro z hz
    by_contra hz'
    exact h ⟨z,hz,hz'⟩
  obtain ⟨u,hu'⟩ := hn
  have hinc : ∀ y : X d, y ∈ L := by
    intro y
    have hcont : Continuous (fun t : ℝ => u + t • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hop := hu.preimage hcont
    have hzero : (0:ℝ) ∈ (fun t : ℝ => u + t • y) ⁻¹' U := by simpa using hu'
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hop _ hzero
    have hm : u + (ε/2) • y ∈ U := he (show ε/2 ∈ Metric.ball (0:ℝ) ε by
      rw [Metric.mem_ball,dist_zero_right, Real.norm_eq_abs, abs_lt]; constructor <;> linarith)
    have hy := L.sub_mem (show u + (ε/2) • y - x ∈ L from hsub hm)
      (show u-x ∈ L from hsub hu')
    rw [show u + (ε/2) • y - x - (u-x) = (ε/2) • y by module] at hy
    simpa only [inv_smul_smul₀ (by positivity : ε/2 ≠ 0)] using L.smul_mem (ε/2)⁻¹ hy
  exact hproper (top_unique fun y _ => hinc y)

private theorem no_touch {a b z : X d} (hx : x ∉ segment ℝ a b)
    (hz : z-x ∉ plane x a b) : Disjoint (segment ℝ x z) (segment ℝ a b) := by
  rw [disjoint_left]
  rintro w ⟨u,v,_,_,huv,hw⟩ h
  have hv : v ≠ 0 := by
    rintro rfl
    rw [add_zero] at huv
    rw [huv,one_smul,zero_smul, add_zero] at hw
    exact hx (hw.symm ▸ h)
  obtain ⟨r,s,_,_,hrs,h'⟩ := h
  have ha : a-x ∈ plane x a b := Submodule.subset_span (by simp)
  have hb : b-x ∈ plane x a b := Submodule.subset_span (by simp)
  have he : v • (z-x) = r • (a-x) + s • (b-x) := by
    calc
      _ = (u • x + v • z) - (u+v) • x := by module
      _ = (r • a + s • b) - (r+s) • x := by rw [hw,h',huv,hrs]
      _ = _ := by module
  have hmem : v • (z-x) ∈ plane x a b := he.symm ▸
    (plane x a b).add_mem ((plane x a b).smul_mem r ha) ((plane x a b).smul_mem s hb)
  exact hz (by simpa [inv_smul_smul₀ hv] using (plane x a b).smul_mem v⁻¹ hmem)

private theorem Cover.avoid (hd : 3 ≤ d) (h : Cover S) (hx : x ∉ S)
    (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, Disjoint (segment ℝ x z) S := by
  induction h generalizing U with
  | empty => exact ⟨U,Subset.rfl,hu,hn,fun _ _ => disjoint_empty _⟩
  | seg a b =>
    obtain ⟨V,hV,hvo,hvn,h⟩ := plane_avoid hd x a b hu hn
    exact ⟨V,hV,hvo,hvn,fun z hz => no_touch hx (h z hz)⟩
  | union _ _ ha hb =>
    obtain ⟨V,hV,hvo,hvn,h⟩ := ha (fun h => hx (.inl h)) hu hn
    obtain ⟨W,hW,hwo,hwn,h'⟩ := hb (fun h => hx (.inr h)) hvo hvn
    exact ⟨W,hW.trans hV,hwo,hwn,fun z hz => disjoint_union_right.mpr ⟨h z (hW hz),h' z hz⟩⟩

private def Reach (U S : Set (X d)) (x y : X d) : Prop :=
  ∃ K : Set (X d), Cover K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K ∧ K ⊆ U \ S

private theorem Reach.refl (h : x ∈ U \ S) : Reach U S x x := by
  have hc : Cover ({x} : Set (X d)) := by simpa using Cover.seg x x
  exact ⟨{x},hc,isConnected_singleton,rfl,rfl,singleton_subset_iff.mpr h⟩

private theorem Reach.trans {z : X d} (h : Reach U S x y) (g : Reach U S y z) :
    Reach U S x z := by
  obtain ⟨K,hK,hc,hx,hy,hi⟩ := h
  obtain ⟨L,hL,hd,hy',hz,hj⟩ := g
  exact ⟨K ∪ L,.union hK hL,hc.union ⟨y,hy,hy'⟩ hd, .inl hx, .inr hz,union_subset hi hj⟩

private theorem Reach.leg {V : Set (X d)} (hc : Convex ℝ V) (hi : V ⊆ U)
    (hx : x ∈ V) (hy : y ∈ V) (h : Disjoint (segment ℝ x y) S) : Reach U S x y :=
  ⟨segment ℝ x y,.seg x y,(convex_segment x y).isConnected ⟨x,left_mem_segment _ _ _⟩,
    left_mem_segment _ _ _,right_mem_segment _ _ _,fun _ hz =>
      ⟨hi (hc.segment_subset hx hy hz), disjoint_left.mp h hz⟩⟩

private theorem local_reach (hd : 3 ≤ d) (hs : Cover S) {V : Set (X d)}
    (ho : IsOpen V) (hc : Convex ℝ V) (hi : V ⊆ U)
    (hx : x ∈ V) (hy : y ∈ V) (hx' : x ∉ S) (hy' : y ∉ S) : Reach U S x y := by
  obtain ⟨A,ha,hao,han,hax⟩ := hs.avoid hd hx' ho ⟨x,hx⟩
  obtain ⟨B,hb,_,⟨z,hz⟩,hby⟩ := hs.avoid hd hy' hao han
  have hz' := ha (hb hz)
  have he : Disjoint (segment ℝ z y) S := by rw [segment_symm]; exact hby z hz
  exact (Reach.leg hc hi hx hz' (hax z (hb hz))).trans (Reach.leg hc hi hz' hy he)

private theorem global_reach (hd : 3 ≤ d) (hu : IsOpen U) (hc : IsConnected U) (hs : Cover S)
    (hx : x ∈ U \ S) (hy : y ∈ U \ S) : Reach U S x y := by
  let R := {z | Reach U S x z}
  let V := interior (S ∪ R)
  let W := interior Rᶜ
  have ho : IsOpen V := isOpen_interior
  have ho' : IsOpen W := isOpen_interior
  have hsplit : U ⊆ V ∪ W := by
    intro c hcu
    obtain ⟨r,hr,hm⟩ := Metric.isOpen_iff.mp hu c hcu
    have hmem := Metric.mem_ball_self (x := c) hr
    by_cases h : (Metric.ball c r ∩ R).Nonempty
    · obtain ⟨u,hub,huR⟩ := h
      have hut : Reach U S x u := huR
      have hus : u ∉ S := by
        obtain ⟨_,_,_,_,hu',hi⟩ := hut
        exact (hi hu').2
      left
      refine interior_maximal (t := Metric.ball c r) ?_ Metric.isOpen_ball hmem
      intro v hv
      by_cases hvs : v ∈ S
      · exact .inl hvs
      exact .inr (hut.trans (local_reach hd hs Metric.isOpen_ball (convex_ball c r) hm
        hub hv hus hvs))
    · right
      exact interior_maximal (s := Rᶜ) (t := Metric.ball c r)
        (fun {v} hv hv' => h ⟨v,hv,hv'⟩) Metric.isOpen_ball hmem
  have hxV : x ∈ V :=
    (hsplit hx.1).resolve_right fun hxW => (interior_subset hxW) (Reach.refl hx)
  by_contra h
  have hyW : y ∈ W :=
    (hsplit hy.1).resolve_left fun hyV => h ((interior_subset hyV).resolve_left hy.2)
  obtain ⟨z,_,hzv,hzw⟩ := hc.2 V W ho ho' hsplit ⟨x,hx.1,hxV⟩ ⟨y,hy.1,hyW⟩
  obtain ⟨_,hi,_,⟨u,hu'⟩,havoid⟩ := hs.avoid hd hx.2 (ho.inter ho') ⟨z,hzv,hzw⟩
  have hn : u ∉ S := disjoint_left.mp (havoid u hu') (right_mem_segment _ _ _)
  exact (interior_subset (hi hu').2) ((interior_subset (hi hu').1).resolve_left hn)

private theorem route_one (hd : 3 ≤ d) (hu : IsOpen U) (hc : IsConnected U) (hs : Cover S)
    (P : Set (X d)) (hp : P.Finite) (hn : P.Nonempty) (hi : P ⊆ U \ S) :
    ∃ K : Set (X d), Cover K ∧ IsConnected K ∧ P ⊆ K ∧ K ⊆ U \ S := by
  obtain ⟨x,hx⟩ := hn
  have hx' := hi hx
  suffices ∃ K : Set (X d), Cover K ∧ IsConnected K ∧ x ∈ K ∧ P ⊆ K ∧ K ⊆ U \ S by
    obtain ⟨K,hk,hc',_,hi',hj⟩ := this
    exact ⟨K,hk,hc',hi',hj⟩
  clear hx
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    obtain ⟨K,hk,hc',hxk,_,hk'⟩ := Reach.refl hx'
    exact ⟨K,hk,hc',hxk,empty_subset _,hk'⟩
  | @insert y s _ _ ih =>
    obtain ⟨K,hk,hc',hxk,hi',hk'⟩ := ih (fun _ h => hi (mem_insert_of_mem _ h))
    obtain ⟨L,hl,hlc,hxl,hyl,hl'⟩ := global_reach hd hu hc hs hx' (hi (mem_insert _ _))
    exact ⟨K ∪ L,.union hk hl,hc'.union ⟨x,hxk,hxl⟩ hlc,.inl hxk,
      insert_subset (.inr hyl) (hi'.trans subset_union_left),union_subset hk' hl'⟩

private theorem route_subset (hd : 3 ≤ d) {ι : Type} [Fintype ι]
    (hu : IsOpen U) (hc : IsConnected U) (P S : ι → Set (X d))
    (hp : ∀ i, (P i).Finite) (hn : ∀ i, (P i).Nonempty)
    (hi : ∀ i, P i ⊆ U) (hs : ∀ i, SegmentFamily (S i))
    (hps : ∀ i, P i ⊆ S i) (hdj : ∀ i j, i ≠ j → Disjoint (P i) (S j))
    (I : Set ι) (hI : I.Finite) :
    ∃ K : ι → Set (X d), (∀ i ∈ I, Cover (K i) ∧ IsConnected (K i) ∧
      P i ⊆ K i ∧ K i ⊆ U) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j)) ∧
      ∀ i ∈ I, ∀ j, i ≠ j → Disjoint (K i) (S j) := by
  classical
  induction I, hI using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i I hiI hI ih =>
    obtain ⟨K,hK,hKK,hKS⟩ := ih
    let A := ⋃ j ∈ ({i} : Set ι)ᶜ, S j
    let B := ⋃ j ∈ I, K j
    have hA : Cover A := cover_union _ (toFinite _) S (fun j _ => (hs j).cover)
    have hB : Cover B := cover_union _ hI K (fun j hj => (hK j hj).1)
    have hp' : P i ⊆ U \ (A ∪ B) := by
      intro x hx
      refine ⟨hi i hx, ?_⟩
      rintro (ha|hb)
      · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp ha
        exact disjoint_left.mp (hdj i j (Ne.symm hj)) hx hxj
      · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hb
        have hji : j ≠ i := fun e => hiI (e ▸ hj)
        exact disjoint_left.mp (hKS j hj i hji) hxj (hps i hx)
    obtain ⟨L,hl,hlc,hpl,hlu⟩ := route_one hd hu hc (.union hA hB) _ (hp i) (hn i) hp'
    have hdK (j) (hj : j ∈ I) : Disjoint L (K j) :=
      disjoint_left.mpr fun _ hx hy => (hlu hx).2 (.inr (mem_iUnion₂.mpr ⟨j,hj,hy⟩))
    have hdS (j) (hj : i ≠ j) : Disjoint L (S j) :=
      disjoint_left.mpr fun _ hx hy => (hlu hx).2 (.inl (mem_iUnion₂.mpr ⟨j,Ne.symm hj,hy⟩))
    have hne (j) (hj : j ∈ I) : j ≠ i := fun e => hiI (e ▸ hj)
    let M := Function.update K i L
    have hm : M i = L := Function.update_self _ _ _
    have hm' (j) (hj : j ∈ I) : M j = K j := Function.update_of_ne (hne j hj) _ _
    refine ⟨M,?_,?_,?_⟩
    · rintro j (rfl|hj)
      · rw [hm]
        exact ⟨hl,hlc,hpl,hlu.trans sdiff_subset⟩
      rw [hm' _ hj]
      exact hK _ hj
    · rintro j (rfl|hj) k (rfl|hk) h
      · exact (h rfl).elim
      · rw [hm,hm' _ hk]
        exact hdK _ hk
      · rw [hm' _ hj,hm]
        exact (hdK _ hj).symm
      rw [hm' _ hj, hm' _ hk]
      exact hKK _ hj _ hk h
    · rintro j (rfl|hj) k h
      · rw [hm]
        exact hdS k h
      rw [hm' _ hj]
      exact hKS _ hj _ h

theorem route_compact {d : ℕ} (hd : 3 ≤ d) {ι : Type} [Fintype ι]
    {U : Set (X d)} (hu : IsOpen U) (hc : IsConnected U)
    (P S : ι → Set (X d))
    (hp : ∀ i, (P i).Finite) (hn : ∀ i, (P i).Nonempty)
    (hi : ∀ i, P i ⊆ U) (hs : ∀ i, SegmentFamily (S i))
    (hps : ∀ i, P i ⊆ S i)
    (hdj : ∀ i j, i ≠ j → Disjoint (P i) (S j)) :
    ∃ K : ι → Set (X d), (∀ i, IsCompact (K i) ∧ IsConnected (K i) ∧
      P i ⊆ K i ∧ K i ⊆ U) ∧
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      ∀ i j, i ≠ j → Disjoint (K i) (S j) := by
  obtain ⟨K,hK,hKK,hKS⟩ := route_subset hd hu hc P S hp hn hi hs hps hdj _ finite_univ
  exact ⟨K,fun i => ⟨(hK i trivial).1.compact,(hK i trivial).2⟩,
    fun i j => hKK i trivial j trivial,fun i => hKS i trivial⟩

end Milton.Elastic
