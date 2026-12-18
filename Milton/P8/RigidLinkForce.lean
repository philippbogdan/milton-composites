import Milton.P8.RigidGeometry

/-!
Each bar imposes one axial equation. Two parallel copies transmit precisely
the required spin reading through an arbitrary chain of short steps.
Dimension three uses two consecutive edge contacts for each joint, so no
equality at an isolated spatial point is used.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory

variable {d : ℕ} {L : Lattice d} {u : X d → X d} {ξ y : X d} {β : ℝ}
variable {m n : Motion d}

namespace Specs
variable (P : Specs d)

theorem sector_center (hξ : P.Offset ξ) (β : ℝ) (I : Finset (Fin d)) :
    P.center ξ β ∈ P.sector ξ β I := by
  have h₁ := P.localPt_time (y := 0) hξ β rfl
  have h₂ := P.localPt_side (y := 0) hξ β rfl
  simp only [center,sector,mem_ofPred_eq,h₁,h₂,Pi.zero_apply,sub_self]
  refine ⟨by norm_num,by intro; norm_num,?_⟩
  intro i _
  by_cases h : i ∈ I <;> norm_num [h,branch,On,Off]

theorem tip_mem (hξ : P.Offset ξ) (β : ℝ) (I : Finset (Fin d)) {i : Fin d}
    (hi : i ≠ P.j) {t : ℝ} (ht : t = if i ∈ I then 1 else -1) :
    P.localPt ξ β (Pi.single i t) ∈ P.sector ξ β I := by
  have hy : (Pi.single i t : X d) P.j = 0 := by simp [hi.symm]
  have h₁ := P.localPt_time hξ β hy
  have h₂ := P.localPt_side hξ β hy
  simp only [sector,mem_ofPred_eq,h₁,h₂,sub_self]
  refine ⟨by norm_num,?_,?_⟩
  · intro k
    by_cases h : k = i
    · subst k
      by_cases h : i ∈ I <;> norm_num [ht,h]
    · norm_num [h]
  · intro k _
    by_cases h : k = i
    · subst k
      by_cases h : i ∈ I <;> norm_num [branch,ht,h,On,Off]
    · by_cases hx : k ∈ I <;> norm_num [h,branch,hx,On,Off]

theorem tip_ne (hξ : P.Offset ξ) (β : ℝ) {i : Fin d} (hi : i ≠ P.j)
    {t : ℝ} (ht : t ≠ 0) :
    P.localPt ξ β (Pi.single i t) ≠ P.center ξ β := by
  intro h
  have hy : (Pi.single i t : X d) P.j = 0 := by simp [hi.symm]
  have he := congrArg (fun p => P.side ξ p i) h
  change P.side ξ (P.localPt ξ β (Pi.single i t)) i = P.side ξ (P.localPt ξ β 0) i at he
  rw [P.localPt_side hξ β hy, P.localPt_side (y := 0) hξ β rfl] at he
  exact ht (by simpa using he)

theorem sectors_agree (hu : Coherent L P.support u)
    (hξ : P.Offset ξ) (hβ : Beta β) {I J : Finset (Fin d)}
    (hm : Matches L u (P.sector ξ β I) m) (hn : Matches L u (P.sector ξ β J) n)
    (ht : d = 2 ∨ ∃ i, i ≠ P.j ∧ (i ∈ I ↔ i ∈ J)) :
    m (L (P.center ξ β)) = n (L (P.center ξ β)) := by
  apply hu.contact _ _ (P.sector_body hξ hβ I) (P.sector_body hξ hβ J)
    (P.sector_sub hξ hβ I) (P.sector_sub hξ hβ J) _ _ hm hn _
    ⟨P.sector_center hξ β I,P.sector_center hξ β J⟩
  rcases ht with h | ⟨i,hi,hij⟩
  · exact Or.inl h
  right
  let t : ℝ := if i ∈ I then 1 else -1
  refine ⟨P.localPt ξ β (Pi.single i t),⟨P.tip_mem hξ β I hi rfl, P.tip_mem hξ β J hi ?_⟩,
    P.tip_ne hξ β hi ?_⟩
  · simp only [t,hij]
  · unfold t
    split <;> norm_num

theorem hinge_match (hd : dimOK d) (hu : Coherent L P.support u)
    (hξ : P.Offset ξ) (hβ : Beta β)
    (hm : Matches L u (P.sector ξ β ∅) m)
    (hn : Matches L u (P.sector ξ β Finset.univ) n) :
    m (L (P.center ξ β)) = n (L (P.center ξ β)) := by
  rcases hd with hd | hd
  · exact P.sectors_agree hu hξ hβ hm hn (Or.inl hd)
  have hex : ∀ j : Fin d, ∃ i k : Fin d, i ≠ j ∧ k ≠ j ∧ k ≠ i := by
    subst d
    decide
  obtain ⟨i,k,hi,hk,hki⟩ := hex P.j
  obtain ⟨p,hp⟩ := hu.rigid _ (P.sector_body hξ hβ {i}) (P.sector_sub hξ hβ {i})
  exact (P.sectors_agree hu hξ hβ hm hp (Or.inr ⟨k,hk,by simp [hki]⟩)).trans
    (P.sectors_agree hu hξ hβ hp hn (Or.inr ⟨i,hi,by simp⟩))

end Specs

namespace Specs
variable (P : Specs d)

theorem inside_left_joint (hξ : P.Offset ξ) :
    P.localPt ξ (-28) 0 ∈ interior P.left ∩ interior (P.sector ξ (-16) ∅) := by
  constructor
  · apply P.arm_inside
    · rw [P.localPt_ax (y := 0) hξ _ rfl]
      linarith [P.radiusSmall]
    · rw [P.localPt_ax (y := 0) hξ _ rfl]
      linarith [P.radiusPos]
    · apply P.transverse_bound hξ
      · rw [P.localPt_time (y := 0) hξ _ rfl]
        norm_num
      · intro i
        rw [P.localPt_side (y := 0) hξ _ rfl]
        norm_num
  · apply P.sector_inside hξ rfl
    · norm_num
    · intro; norm_num
    · intro i _
      norm_num [strictBranch]

theorem inside_right_joint (hξ : P.Offset ξ) :
    P.localPt ξ 28 0 ∈ interior P.right ∩ interior (P.sector ξ 16 Finset.univ) := by
  constructor
  · apply P.arm_inside
    · rw [P.localPt_ax (y := 0) hξ _ rfl]
      linarith [P.radiusPos]
    · rw [P.localPt_ax (y := 0) hξ _ rfl]
      linarith [P.radiusSmall]
    · apply P.transverse_bound hξ
      · rw [P.localPt_time (y := 0) hξ _ rfl]
        norm_num
      · intro i
        rw [P.localPt_side (y := 0) hξ _ rfl]
        norm_num
  · apply P.sector_inside hξ rfl
    · norm_num
    · intro; norm_num
    · intro i _
      norm_num [strictBranch]

theorem inside_bar (hξ : P.Offset ξ) :
    P.localPt ξ 0 0 ∈ interior (P.sector ξ (-16) Finset.univ) ∩
      interior (P.sector ξ 16 ∅) := by
  constructor
  · apply P.sector_inside hξ rfl
    · norm_num
    · intro; norm_num
    · intro i _
      norm_num [strictBranch]
  · apply P.sector_inside hξ rfl
    · norm_num
    · intro; norm_num
    · intro i _
      norm_num [strictBranch]

theorem bar_vector (ξ : X d) :
    P.center ξ 16 - P.center ξ (-16) = (32 * P.r) • P.b := by
  unfold center localPt
  module

theorem axial_match (hd : dimOK d) (hu : Coherent L P.support u)
    (hm : Matches L u P.left m) (hn : Matches L u P.right n) (hξ : P.Offset ξ) :
    dotProduct (L P.b) (n (L (P.center ξ 16)) - m (L (P.center ξ (-16)))) = 0 := by
  have hl : Beta (-16) := Or.inl rfl
  have hr : Beta 16 := Or.inr rfl
  obtain ⟨l,hlm⟩ := hu.rigid _ (P.sector_body hξ hl ∅) (P.sector_sub hξ hl ∅)
  obtain ⟨p,hp⟩ := hu.rigid _ (P.sector_body hξ hl Finset.univ) (P.sector_sub hξ hl _)
  obtain ⟨p',hp'⟩ := hu.rigid _ (P.sector_body hξ hr ∅) (P.sector_sub hξ hr ∅)
  obtain ⟨r,hrm⟩ := hu.rigid _ (P.sector_body hξ hr Finset.univ) (P.sector_sub hξ hr _)
  obtain ⟨h₁,h₂⟩ := P.inside_left_joint hξ
  obtain ⟨h₃,h₄⟩ := P.inside_right_joint hξ
  obtain ⟨h₅,h₆⟩ := P.inside_bar hξ
  have hm' := hm.unique hlm h₁ h₂
  have hn' := hn.unique hrm h₃ h₄
  have hpp := hp.unique hp' h₅ h₆
  rw [hm',hn',P.hinge_match hd hu hξ hl hlm hp,← P.hinge_match hd hu hξ hr hp' hrm,
    ← hpp,p.diff,← map_sub,P.bar_vector,map_smul,map_smul,dotProduct_smul,p.skew,smul_zero]

end Specs

namespace Specs
variable (P : Specs d)

theorem axial_eq (hd : dimOK d) (hu : Coherent L P.support u)
    (hm : Matches L u P.left m) (hn : Matches L u P.right n) (hξ : P.Offset ξ) :
    dotProduct (L P.b) (n (L P.q) - m 0) =
      (dotProduct (L P.b) (m.rot (L P.q)) + dotProduct (L P.b) (n.rot (L P.q))) / 2 +
        dotProduct (L P.b) (m.rot (L ξ)) - dotProduct (L P.b) (n.rot (L ξ)) := by
  have he := P.axial_match hd hu hm hn hξ
  simp only [center,localPt,add_zero,map_add,map_zero,map_smul,
    dotProduct_sub,dotProduct_add,dotProduct_smul,m.skew (L P.b),n.skew (L P.b),smul_eq_mul,mul_zero] at he ⊢
  linarith only [he]

theorem deduced (hd : dimOK d) : Deduced L P.q P.b P.support := by
  intro u hu
  obtain ⟨m,hm⟩ := hu.rigid _ P.left_body P.left_sub
  obtain ⟨n,hn⟩ := hu.rigid _ P.right_body P.right_sub
  have h₀ := P.axial_eq hd hu hm hn (ξ := 0) (Or.inl rfl)
  have h₁ := P.axial_eq hd hu hm hn (ξ := P.eta) (Or.inr rfl)
  simp only [map_zero,dotProduct_zero,add_zero,sub_zero,dotProduct_sub] at h₀
  simp only [eta,map_sub,map_smul,map_zero,add_zero,dotProduct_smul,dotProduct_sub,m.skew (L P.b),n.skew (L P.b),
    smul_eq_mul,sub_zero] at h₁
  have hs : dotProduct (L P.b) (n.rot (L P.q)) = dotProduct (L P.b) (m.rot (L P.q)) := by
    apply mul_left_cancel₀ P.offsetPos.ne'
    linarith only [h₀,h₁]
  refine ⟨_,_,hm.near P.left_inside,hn.near P.right_inside,?_,hs⟩
  change dotProduct (L P.b) (n (L P.q) - m (L 0)) = dotProduct (L P.b) (m.rot (L P.q))
  simp only [map_zero,add_zero,dotProduct_sub]
  linarith only [h₀,hs]

end Specs

end Milton.P8.Rigid
