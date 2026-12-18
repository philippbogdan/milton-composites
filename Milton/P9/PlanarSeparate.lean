import Milton.P9.PlanarLinks

/-!
# Separation of all closed bar regions

The two faces are separated by their transverse margins. Within one
face the links have different heights from the oblique bars. Within
a half tile it remains to distinguish the two centers on each side,
using the exact sheared transverse coordinate.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Set
variable {g : Size} {e x : Pt} {i j : I} {k k' : Fin g.n} {σ u β σ' u' β' : Bool}
variable {h h' : Fin (2*g.n-1)}

theorem oblique_link (he : ∀ j, |e j| ≤ 1)
    (ha : x ∈ (oblique g e i k σ u β).region) (hb : x ∈ (link g j h u').region) :
    False := by
  have hij := (oblique_face he ha).unique (link_face hb)
  subst j
  obtain ⟨hl,hr⟩ := link_axial hb
  have h₁ := (oblique_axial ha).1
  rw [abs_of_pos (g.pos.trans_le hl)] at h₁
  linarith [g.pos]

theorem oblique_unique (he : ∀ j, |e j| ≤ 1)
    (ha : x ∈ (oblique g e i k σ u β).region)
    (hb : x ∈ (oblique g e j k' σ' u' β').region) :
    i = j ∧ k = k' ∧ σ = σ' ∧ u = u' ∧ β = β' := by
  have hij := (oblique_face he ha).unique (oblique_face he hb)
  subst j
  have hβ : β = β' := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (oblique_bounds ha).1
    obtain ⟨h₃,h₄⟩ := abs_le.mp (oblique_bounds hb).1
    unfold Size.ρ height at h₁ h₂ h₃ h₄
    cases β <;> cases β' <;> try rfl
    all_goals norm_num at h₁ h₂ h₃ h₄ ⊢; linarith only [g.pos,h₁,h₂,h₃,h₄]
  subst β'
  have hl : k = k' ∧ σ = σ' := by
    obtain ⟨h₁,h₂⟩ := oblique_tangent he ha
    obtain ⟨h₃,h₄⟩ := oblique_tangent he hb
    rcases lane_order g k k' σ σ' with h|h|h
    · exact h
    · linarith only [h,h₂,h₃]
    · linarith only [h,h₁,h₄]
  obtain ⟨rfl,rfl⟩ := hl
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (oblique_bounds ha).2
  obtain ⟨h₃,h₄⟩ := abs_le.mp (oblique_bounds hb).2
  unfold Size.ρ center at h₁ h₂ h₃ h₄
  cases u <;> cases u' <;> try rfl
  all_goals norm_num at h₁ h₂ h₃ h₄ ⊢; linarith only [g.tiny,h₁,h₂,h₃,h₄]

theorem link_unique (ha : x ∈ (link g i h u).region)
    (hb : x ∈ (link g j h' u').region) : i = j ∧ h = h' ∧ u = u' := by
  have hij := (link_face ha).unique (link_face hb)
  subst j
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (link_bounds ha).1
    obtain ⟨h₃,h₄⟩ := abs_le.mp (link_bounds hb).1
    unfold Size.ρ midway at h₁ h₂ h₃ h₄
    rcases lt_trichotomy h h' with he|he|he
    · have hlt : (h.val:ℝ) + 1 ≤ h'.val := by
        exact_mod_cast (show h.val+1 ≤ h'.val from he)
      linarith only [h₂,h₃,g.tiny,hlt]
    · exact he
    · have hlt : (h'.val:ℝ) + 1 ≤ h.val := by
        exact_mod_cast (show h'.val+1 ≤ h.val from he)
      linarith only [h₁,h₄,g.tiny,hlt]
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (link_bounds ha).2
    obtain ⟨h₃,h₄⟩ := abs_le.mp (link_bounds hb).2
    unfold Size.ρ cross at h₁ h₂ h₃ h₄
    cases u <;> cases u' <;> try rfl
    all_goals norm_num at h₁ h₂ h₃ h₄ ⊢; linarith only [g.pos,h₁,h₂,h₃,h₄]

theorem separate (g : Size) (he : ∀ j, |e j| ≤ 1) :
    Pairwise fun a b => Disjoint (rod g e a).region (rod g e b).region := by
  intro a b hne
  apply disjoint_left.mpr
  intro x ha hb
  apply hne
  rcases a with ⟨i,k,σ,u,β⟩|⟨i,h,u⟩ <;> rcases b with ⟨j,k',σ',u',β'⟩|⟨j,h',u'⟩ <;>
    simp only [rod] at ha hb
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := oblique_unique he ha hb
    rfl
  · exact (oblique_link he ha hb).elim
  · exact (oblique_link he hb ha).elim
  · obtain ⟨rfl,rfl,rfl⟩ := link_unique ha hb
    rfl

theorem rod_face (he : ∀ j, |e j| ≤ 1) (a : Rod g) (hx : x ∈ (rod g e a).region) :
    ∃ i, InFace g i x := by
  rcases a with ⟨i,k,σ,u,β⟩|⟨i,h,u⟩ <;> simp only [rod] at hx
  · exact ⟨i,oblique_face he hx⟩
  · exact ⟨i,link_face hx⟩

theorem layout (g : Size) (e : Pt) (he : ∀ j, |e j| ≤ 1) :
    Layout g (piece g) (rod g e) 2 := by
  refine ⟨piece_compact g,g.core_block.trans (subset_iUnion (piece g) none),
    ?_,?_,?_,?_,?_,separate g he⟩
  · simp only [Rod,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  · rintro (⟨i,k,σ,u,β⟩|⟨i,h,u⟩) <;> rfl
  · rintro (⟨i,k,σ,u,β⟩|⟨i,h,u⟩)
    · exact ray_norm_le i (by norm_num) (slope_bound g he i σ β)
    · exact ray_norm_le (perp i) (d := 0) (by norm_num) (by norm_num)
  · intro a x hx
    obtain ⟨i,h⟩ := rod_face he a hx
    exact h.stay
  · intro a
    apply disjoint_left.mpr
    intro x h hx
    obtain ⟨i,hi⟩ := rod_face he a hx
    exact hi.far h

end Milton.P9.Planar.Diag
