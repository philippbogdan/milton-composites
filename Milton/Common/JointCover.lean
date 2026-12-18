import Milton.Common.SmoothCutoff

/-!
Local properties stable under overlapping unions pass to a neighborhood
of every compact subset of a connected open set. For the finite covering
argument all pieces are chosen to contain the same base point.
-/
namespace Milton
open Set Filter Topology

theorem joint_cover {E : Type*} [TopologicalSpace E] {U K : Set E}
    (hc : IsConnected U) (hk : IsCompact K) (hku : K ⊆ U)
    (P : Set E → Prop) (ho : ∀ A, P A → IsOpen A)
    (hloc : ∀ x ∈ U, ∃ A, x ∈ A ∧ A ⊆ U ∧ P A)
    (hmerge : ∀ A B, P A → P B → (A ∩ B).Nonempty → P (A ∪ B)) :
    ∃ A, K ⊆ A ∧ A ⊆ U ∧ P A := by
  obtain ⟨a,ha⟩ := hc.nonempty
  let V := {x | ∃ A, x ∈ A ∧ a ∈ A ∧ A ⊆ U ∧ P A}
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨A,hx,haA,hu,hA⟩
    exact Filter.mem_of_superset ((ho A hA).mem_nhds hx) fun y hy =>
      ⟨A,hy,haA,hu,hA⟩
  have haV : a ∈ V := by
    obtain ⟨A,haA,hu,hA⟩ := hloc a ha
    exact ⟨A,haA,haA,hu,hA⟩
  have hvu : U ⊆ V := by
    apply hc.isPreconnected.subset_of_closure_inter_subset hv ⟨a,ha,haV⟩
    rintro x ⟨hx,hxU⟩
    obtain ⟨A,hxA,haU,hA⟩ := hloc x hxU
    obtain ⟨y,hyA,B,hyB,hb,hbu,hB⟩ := mem_closure_iff.mp hx _ (ho A hA) hxA
    exact ⟨A ∪ B,Or.inl hxA,Or.inr hb,union_subset haU hbu,
      hmerge A B hA hB ⟨y,hyA,hyB⟩⟩
  let Q (S : Set E) := ∃ A, S ⊆ A ∧ a ∈ A ∧ A ⊆ U ∧ P A
  have hq : Q K := by
    apply hk.induction_on (p := Q)
    · obtain ⟨A,haA,hu,hA⟩ := hloc a ha
      exact ⟨A,empty_subset _,haA,hu,hA⟩
    · rintro _ _ hst ⟨A,ht,haA,hu,hA⟩
      exact ⟨A,hst.trans ht,haA,hu,hA⟩
    · rintro _ _ ⟨A,hs,haA,hu,hA⟩ ⟨B,ht,haB,hv,hB⟩
      exact ⟨A ∪ B,union_subset_union hs ht,Or.inl haA,union_subset hu hv,
        hmerge A B hA hB ⟨a,haA,haB⟩⟩
    · intro x hx
      obtain ⟨A,hxA,haA,hu,hA⟩ := hvu (hku hx)
      exact ⟨A,mem_nhdsWithin_of_mem_nhds ((ho A hA).mem_nhds hxA),
        A,Subset.rfl,haA,hu,hA⟩
  obtain ⟨A,hkA,_,hu,hA⟩ := hq
  exact ⟨A,hkA,hu,hA⟩

end Milton
