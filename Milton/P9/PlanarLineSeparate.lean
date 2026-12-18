import Milton.P9.PlanarLineBars

/-!
# One layout with disjoint closed bars

The diagonal pair crosses above the end of each face. Each other
bar lies in the central part of its own tile, strictly below that
corner. The count is four times the number of tiles plus two.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set
variable {g : Size} {S : V 2} {B : ℝ} {x : Pt} {i j : I}
  {k k' : Fin g.n} {u u' β β' : Bool}

theorem oblique_link (hA : Allowed g S B) (ha : x ∈ (oblique g S i k β).region)
    (hb : x ∈ (link g u).region) : False := by
  linarith [(oblique_face hA ha).tangent.2,(link_corner hb (perp i)).1,g.pos]

theorem oblique_unique (hA : Allowed g S B) (ha : x ∈ (oblique g S i k β).region)
    (hb : x ∈ (oblique g S j k' β').region) : i = j ∧ k = k' ∧ β = β' := by
  have hij := (oblique_face hA ha).unique (oblique_face hA hb)
  subst j
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := oblique_tangent hA ha
    obtain ⟨h₃,h₄⟩ := oblique_tangent hA hb
    rcases lt_trichotomy k k' with he|he|he
    · have hlt : (k.val:ℝ) + 1 ≤ k'.val := by
        exact_mod_cast (show k.val+1 ≤ k'.val from he)
      linarith only [h₂,h₃,hlt]
    · exact he
    · have hlt : (k'.val:ℝ) + 1 ≤ k.val := by
        exact_mod_cast (show k'.val+1 ≤ k.val from he)
      linarith only [h₁,h₄,hlt]
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (oblique_bounds ha).1
    obtain ⟨h₃,h₄⟩ := abs_le.mp (oblique_bounds hb).1
    unfold Size.ρ height at h₁ h₂ h₃ h₄
    cases β <;> cases β' <;> try rfl
    all_goals norm_num at h₁ h₂ h₃ h₄ ⊢; linarith only [g.pos,h₁,h₂,h₃,h₄]

theorem link_unique (ha : x ∈ (link g u).region) (hb : x ∈ (link g u').region) :
    u = u' := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (link_bounds ha).2
  obtain ⟨h₃,h₄⟩ := abs_le.mp (link_bounds hb).2
  unfold Size.ρ center at h₁ h₂ h₃ h₄
  cases u <;> cases u' <;> try rfl
  all_goals norm_num at h₁ h₂ h₃ h₄ ⊢; linarith only [g.pos,h₁,h₂,h₃,h₄]

theorem separate (hA : Allowed g S B) :
    Pairwise fun a b => Disjoint (rod g S a).region (rod g S b).region := by
  intro a b hne
  apply disjoint_left.mpr
  intro x ha hb
  apply hne
  rcases a with ⟨i,k,β⟩|u <;> rcases b with ⟨j,k',β'⟩|u' <;>
    simp only [rod] at ha hb
  · obtain ⟨rfl,rfl,rfl⟩ := oblique_unique hA ha hb
    rfl
  · exact (oblique_link hA ha hb).elim
  · exact (oblique_link hA hb ha).elim
  · exact congrArg Sum.inr (link_unique ha hb)

theorem link_stay (hx : x ∈ (link g u).region) : x ∈ shifted g.L (fun _ => g.w) := by
  rw [g.shifted_eq]
  apply Size.mem_square.mpr
  intro j
  obtain ⟨hl,hu⟩ := link_corner hx j
  unfold Size.w
  constructor <;> linarith [g.pos,g.tiny,g.two]

theorem link_far (hx : x ∈ (link g u).region) : x ∉ g.core := by
  intro h
  linarith [(Size.mem_square.mp h 0).2,(link_corner hx 0).1,g.wpos,g.pos]

theorem layout (hA : Allowed g S B) : Layout g (piece g) (rod g S) B := by
  refine ⟨piece_compact g,g.core_block.trans (subset_iUnion (piece g) none),
    ?_,?_,?_,?_,?_,separate hA⟩
  · simp only [Rod,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have := g.many
    omega
  · rintro (⟨i,k,β⟩|u) <;> rfl
  · rintro (⟨i,k,β⟩|u)
    · exact ray_norm_le i (by linarith [hA.two]) (hA.slopes i β)
    · exact ray_norm_le 0 (d := -1) (by linarith [hA.two]) (by norm_num; linarith [hA.two])
  · intro a x hx
    rcases a with ⟨i,k,β⟩|u <;> simp only [rod] at hx
    · exact (oblique_face hA hx).stay
    · exact link_stay hx
  · intro a
    apply disjoint_left.mpr
    intro x h hx
    rcases a with ⟨i,k,β⟩|u <;> simp only [rod] at hx
    · exact (oblique_face hA hx).far h
    · exact link_far hx h

end Milton.P9.Planar.Single
