import Milton.Common.LayerEnergy

/-!
Pass the simultaneous slab inequalities to the fixed-fraction closures.
The shifts are selected before taking a subsequence or testing a load.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {A B R : Family d} {t : ℝ} {k : Frequency d}

theorem layerOK_closed (S : Set (Pair d)) (hS : IsCompact S)
    (k : Frequency d) (t : ℝ) :
    IsClosed {a : Pair d × Pair d | ∃ p ∈ S, layerOK a.1 a.2 p k t} := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let L : Set ((Pair d × Pair d) × S) := {a | layerOK a.1.1 a.1.2 a.2.val k t}
  have he : {a : Pair d × Pair d | ∃ p ∈ S, layerOK a.1 a.2 p k t} = Prod.fst '' L := by
    ext a
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(a,⟨p,hp⟩),h,rfl⟩
    · rintro ⟨⟨a,⟨p,hp⟩⟩,h,rfl⟩
      exact ⟨p,hp,h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  unfold L layerOK
  apply closed_forall
  intro σ
  apply closed_forall
  intro F
  apply closed_forall
  intro G
  by_cases hs : symbol σ (frequency (cube d) k) (F-G)
  case neg => simp [hs]
  simp only [hs, true_implies]
  have h (X : V d) := (continuous_quad X).comp (continuous_pick σ)
  exact isClosed_le
    ((h _).comp (continuous_subtype_val.comp continuous_snd))
    ((continuous_const.mul ((h _).comp continuous_fst.fst)).add
      (continuous_const.mul ((h _).comp continuous_fst.snd)))

def cubeLayoutPairs (A : Family d) : Set (Pair d) :=
  {p | ∃ W, A W ∧ effective (cube d) W p}

private theorem lift_prod {E : Type*} [TopologicalSpace E] {s u : Set E} {P : Set (E × E)}
    (hc : IsClosed P) (h : ∀ p ∈ s, ∀ q ∈ u, (p,q) ∈ P)
    {p q : E} (hp : p ∈ closure s) (hq : q ∈ closure u) : (p,q) ∈ P := by
  have hm : (p,q) ∈ closure (s ×ˢ u) := by
    rw [closure_prod_eq]
    exact ⟨hp,hq⟩
  have sub : s ×ˢ u ⊆ P := fun x hx => h _ hx.1 _ hx.2
  exact closure_minimal sub hc hm

theorem layer_of_closure (hr : IsCompact (pairs R)) (k : Frequency d) (t : ℝ)
    (h : ∀ p ∈ cubeLayoutPairs A, ∀ q ∈ cubeLayoutPairs B,
      ∃ r ∈ pairs R, layerOK p q r k t)
    {p q : Pair d} (hp : p ∈ closure (cubeLayoutPairs A)) (hq : q ∈ closure (cubeLayoutPairs B)) :
    ∃ r ∈ pairs R, layerOK p q r k t := by
  exact lift_prod (s := cubeLayoutPairs A) (u := cubeLayoutPairs B) (p := p) (q := q)
    (P := {x | ∃ r ∈ pairs R, layerOK x.1 x.2 r k t})
    (layerOK_closed _ hr k t) h hp hq

theorem exists_layer_subseq (hm : ClosedMix A B R t) (ha : Stable A) (hb : Stable B)
    (hr : IsCompact (pairs R)) (hall : realizesAll R) {W Z : Density d}
    (hW : A W) (hZ : B Z) (hk : k ≠ 0) :
    ∃ p ∈ pairs R, ∃ (N : ℕ → ℕ) (s : ℕ → UnitAddCircle) (s₀ : UnitAddCircle)
      (P : ℕ → Pair d), (∀ j, N j ≠ 0) ∧ Tendsto N atTop atTop ∧
      Tendsto s atTop (𝓝 s₀) ∧ Tendsto P atTop (𝓝 p) ∧
      (∀ j, R (layer W Z k t (s j) (N j))) ∧
      (∀ j, effective (cube d) (layer W Z k t (s j) (N j)) (P j)) := by
  have hex (j : ℕ) : ∃ u, R (layer W Z k t u (j+1)) :=
    hm _ _ (ha hW (mp_nsmul (Nat.succ_ne_zero j))) (hb hZ (mp_nsmul (Nat.succ_ne_zero j))) k hk
  choose u hu using hex
  choose U hU using (fun j => hall _ (hu j) (cube d))
  have hmem (j) : (U j, u j) ∈ pairs R ×ˢ (univ : Set UnitAddCircle) :=
    ⟨subset_closure ⟨_,_,hu j,hU j⟩,mem_univ _⟩
  obtain ⟨⟨p,s₀⟩,⟨hp,_⟩,φ,hφ,hlim⟩ := (hr.prod isCompact_univ).tendsto_subseq hmem
  refine ⟨p,hp,fun j => φ j + 1,u ∘ φ,s₀,U ∘ φ,
    fun _ => Nat.succ_ne_zero _, ?_,
    (continuous_snd.tendsto (p,s₀)).comp hlim, (continuous_fst.tendsto (p,s₀)).comp hlim,
    fun j => hu (φ j), fun j => hU (φ j)⟩
  exact tendsto_atTop_mono (fun _ => Nat.le_succ _) hφ.tendsto_atTop

theorem cube_layer (hc : SlabDensity d) (hl : LocalDensity d)
    (hm : ClosedMix A B R t) (ha : Stable A) (hb : Stable B)
    (hr : IsCompact (pairs R)) (hall : realizesAll R)
    (hga : ∃ h, ∀ W, A W → Good W h) (hgb : ∃ h, ∀ Z, B Z → Good Z h)
    (hgr : ∃ h, ∀ V, R V → Good V h)
    (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (a : Pair d) (ha' : a ∈ cubeLayoutPairs A) (b : Pair d) (hb' : b ∈ cubeLayoutPairs B) :
    ∃ p ∈ pairs R, layerOK a b p k t := by
  obtain ⟨_, ga⟩ := hga
  obtain ⟨_, gb⟩ := hgb
  obtain ⟨_, gr⟩ := hgr
  obtain ⟨W,hW,eW⟩ := ha'
  obtain ⟨Z,hZ,eZ⟩ := hb'
  obtain ⟨p,hp,N,s,s₀,P,hn,hN,hs,hP,hR,he⟩ :=
    exists_layer_subseq hm ha hb hr hall hW hZ hk
  refine ⟨p,hp,?_⟩
  intro σ F G hFG
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨_,⟨u,hu,_,rfl⟩,_,h₁⟩ :=
    (eW.2 σ F).exists_between (lt_add_of_pos_right (quad (pick a σ) F) hδ)
  obtain ⟨_,⟨v,hv,_,rfl⟩,_,h₂⟩ :=
    (eZ.2 σ G).exists_between (lt_add_of_pos_right (quad (pick b σ) G) hδ)
  refine (energy_le_pasted hk ht hc hl (ga W hW) (gb Z hZ)
    hn hN hs (fun j => gr _ (hR j)) he hP hFG hu hv).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left h₁.le ht.1
  have h₄ := mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr ht.2)
  linarith

theorem layer_of_density (hc : SlabDensity d) (hl : LocalDensity d)
    (hm : ClosedMix A B R t) (ha : Stable A) (hb : Stable B)
    (hr : IsCompact (pairs R)) (hall : realizesAll R)
    (hga : ∃ h, ∀ W, A W → Good W h) (hgb : ∃ h, ∀ Z, B Z → Good Z h)
    (hgr : ∃ h, ∀ V, R V → Good V h)
    (hca : pairs A = closure (cubeLayoutPairs A)) (hcb : pairs B = closure (cubeLayoutPairs B))
    (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {a b : Pair d} (haa : a ∈ pairs A) (hbb : b ∈ pairs B) :
    ∃ p ∈ pairs R, layerOK a b p k t := by
  rw [hca] at haa
  rw [hcb] at hbb
  exact layer_of_closure hr k t (cube_layer hc hl hm ha hb hr hall hga hgb hgr hk ht) haa hbb

end Milton.Bounds
