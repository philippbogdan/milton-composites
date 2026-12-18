import Milton.P9.PlanarSingleEnds

/-!
# A one-dimensional retained space in the plane

Scale one equilibrated response to any prescribed unit load in its
span. All period sizes have the same bound after choosing the slopes
and strip width from the given stress.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.Bounds Set
open scoped InnerProductSpace

theorem available {S : V 2} (hS : Good S) : Available (Submodule.span ℝ {S}) := by
  have hn : S ≠ 0 := by
    intro he
    exact (hS 0).1 (by rw [he]; rfl)
  have hp := norm_pos_iff.mpr hn
  let B := sizeBound S
  have hB : 2 ≤ B := hS.two
  have hb : 0 < B := by linarith
  let a := 1/(20000*B)
  have ha : 0 < a := by unfold a; positivity
  have ht : a ≤ 1/10000 := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let s : Size := ⟨2,le_rfl,a,ha,ht⟩
  have hs : 20*sizeBound S*s.a ≤ 1/100 := by
    change 20*B*(1/(20000*B)) ≤ 1/100
    field_simp
    linarith
  obtain ⟨C,hC,h⟩ := bound s hS hs
  refine ⟨max B (‖S‖⁻¹*C),hb.le.trans (le_max_left _ _),fun δ hδ => ?_⟩
  obtain ⟨g,hg,hδ'⟩ := s.larger δ hδ
  have ha' := hS.allowed g (by rw [hg]; exact hs)
  have hr := ready g S B ha'
  have hl : Layout g (piece g) (rod g S) (max B (‖S‖⁻¹*C)) :=
    { hr.1 with slopes := fun k => (hr.1.slopes k).trans (le_max_left _ _) }
  refine ⟨g,Patch,Rod g,inferInstance,inferInstance,piece g,rod g S,hδ',
    hl,hr.2,fun H hH hh => ?_⟩
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hH
  rw [norm_smul,Real.norm_eq_abs] at hh
  have hr' : |r| ≤ ‖S‖⁻¹ := by rw [← one_div,le_div_iff₀ hp]; exact hh
  exact ⟨_,((full ha' hr (h g hg)).scale r).mono
    ((mul_le_mul_of_nonneg_right hr' hC.le).trans (le_max_right _ _))⟩

end Milton.P9.Planar.Single

namespace Milton.P9
open Milton.Elastic Milton.Bounds

theorem planeLine_core (S : V 2)
    (hS : ∀ i, S.val (i,i) ≠ 0 ∧ S.val (i,i) + S.val (0,1) ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    BarsOn (Submodule.span ℝ {S}) (fun L K => cubic L K ∧ Core L η ⊆ K) :=
  (Planar.Single.available (S := S) hS).core η hη

theorem planeLine : PlaneLine := fun S hS =>
  (Planar.Single.available (S := S) hS).bars

end Milton.P9
