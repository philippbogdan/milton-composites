import Milton.P8.RigidLinkSpin

/-!
Recovery in one short step. The correction is Lipschitz on the entire
coordinate space and has fixed arm formulas on both end neighborhoods.
Every supported sector receives a skew motion up to its boundary.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory

variable {d : ℕ} {L : Lattice d} {A : X d →L[ℝ] X d} {v ξ : X d} {β : ℝ}

namespace Specs
variable (P : Specs d)

theorem left_conduct (L : Lattice d) (v : X d) (hξ : P.Offset ξ) (hβ : Beta β)
    (I : Finset (Fin d)) :
    ∃ B : X d →L[ℝ] X d, Spin B ∧ ∀ x ∈ P.sector ξ β I,
      P.conduct L v (-16) x = B (L (x - P.center ξ (-16))) := by
  rcases hβ with rfl | rfl
  · exact ⟨_,P.activeSpin_skew L v I,fun _ hx => P.conduct_eq L v hξ hx.2.1 hx.2.2⟩
  · refine ⟨_,P.activeSpin_skew L v Finset.univ,?_⟩
    intro x hx
    apply P.conduct_eq L v hξ hx.2.1
    intro i _
    simp only [branch,Finset.mem_univ,ite_true]
    exact On.far (by linarith [(abs_le.mp hx.1).1]) ((hx.2.1 i).trans (by norm_num))

theorem right_conduct (L : Lattice d) (v : X d) (hξ : P.Offset ξ) (hβ : Beta β)
    (I : Finset (Fin d)) :
    ∃ B : X d →L[ℝ] X d, Spin B ∧ ∀ x ∈ P.sector ξ β I,
      P.conduct L v 16 x = B (L (x - P.center ξ 16)) := by
  rcases hβ with rfl | rfl
  · refine ⟨_,P.activeSpin_skew L v ∅,?_⟩
    intro x hx
    apply P.conduct_eq L v hξ hx.2.1
    intro i _
    simp only [branch,Finset.notMem_empty,ite_false]
    exact Off.far (by linarith [(abs_le.mp hx.1).2]) ((hx.2.1 i).trans (by norm_num))
  · exact ⟨_,P.activeSpin_skew L v I,fun _ hx => P.conduct_eq L v hξ hx.2.1 hx.2.2⟩

def velocity (L : Lattice d) (A : X d →L[ℝ] X d) (v : X d) (x : X d) :=
  A (L x) + P.transfer L v x

theorem velocity_sector (hA : Spin A) (L : Lattice d) (v : X d)
    (hξ : P.Offset ξ) (hβ : Beta β) (I : Finset (Fin d)) :
    ExactRigid L (P.sector ξ β I) (P.velocity L A v) := by
  obtain ⟨B,hB,h₁⟩ := P.left_conduct L v hξ hβ I
  obtain ⟨C,hC,h₂⟩ := P.right_conduct L v hξ hβ I
  have hs : Spin (A+B-C) := by
    intro x
    rw [sub_apply,add_apply,dotProduct_sub,dotProduct_add,hA x,hB x,hC x,add_zero,sub_zero]
  let m : Motion d := ⟨C (L (P.center ξ 16)) - B (L (P.center ξ (-16))),A+B-C,hs⟩
  apply (P.sector_body hξ hβ I).exact m
  intro x hx
  simp only [velocity,transfer,h₁ x hx,h₂ x hx,m,map_sub,sub_apply,add_apply]
  abel

theorem velocity_rigid (hA : Spin A) (hv : dotProduct (L P.b) v = 0) :
    ExactRigid L P.support (P.velocity L A v) := by
  apply exactRigid_iUnion
  rintro ((_ | _) | ⟨a,e,I⟩)
  · apply P.left_body.exact ⟨0,A,hA⟩
    intro x hx
    rw [velocity,P.transfer_zero L v (P.left_time hx.2.1),add_zero]
    exact (zero_add _).symm
  · apply P.right_body.exact ⟨v,A,hA⟩
    intro x hx
    rw [velocity,P.transfer_full hv (P.right_time hx.1)]
    exact add_comm _ _
  · exact P.velocity_sector hA L v (P.offIndex_ok a) (endIndex_ok e) I

end Specs
namespace Specs
variable (P : Specs d)

theorem realized : Realized L P.q P.b P.support := by
  intro H A hA hv
  let v := stretch H (L P.q) - A (L P.q)
  let f (x : X d) := P.velocity L A v x - stretch H (L x)
  have hL := IsLip.clm L.toContinuousLinearMap
  refine ⟨f,?_,?_,?_,?_⟩
  · exact (((IsLip.clm A).comp hL).add (P.transfer_lip L v)).sub
      ((IsLip.clm (stretchMap H)).comp hL)
  · intro x hx
    unfold f
    rw [velocity,P.transfer_zero L v (P.left_ball hx),add_zero]
  · intro x hx
    unfold f
    rw [velocity,P.transfer_full hv (P.right_ball hx),map_sub,map_sub,stretch_sub]
    abel
  · apply (P.velocity_rigid hA hv).congr
    intro x _
    exact (add_sub_cancel _ _).symm

end Specs
end Milton.P8.Rigid
