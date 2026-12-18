import Milton.P8.FiniteRegular
import Milton.P8.Exteriors
import Milton.P8.Release

/-! A stronger geometric construction supplies a second route to release.
It actually forces the whole response range into the retained subspace
even after removing solid, since the supported dual fields persist. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {R : Submodule ℝ (V d)} {ε : ℝ} {c : Cell d} {K : Set (X d)}

theorem Exterior.data_void (h : Exterior .void R ε c K) (hε : 0 < ε) :
    FrameData .void R ε c K := by
  refine ⟨(h.finite rfl).regular,h.openK,h.inside,h.solid,h.large,?_,h.recovery⟩
  intro c' D A hL hs hD hA F hF
  have hz := (R.mem_orthogonal F).mp hF _ (h.range hL hs hD hA F)
  rw [quad,real_inner_comm,hz]
  positivity

theorem lemma87_of_exteriors (hloc : LocalTests) (hp : PorousExteriors)
    (hr : RigidContact) : Lemma87 := by
  intro d hd C hC p D f A ha hA e he
  have hne : e ≠ 0 := fun hz => by simp [hz] at he
  apply (short_compressed ha hne).joint hloc hd (material_pd p hC) ha hA
  intro ε hε
  cases p with
  | void =>
    obtain ⟨c,K,h⟩ := all_exteriors hp hr hd .void (Submodule.span ℝ {e})ᗮ ε hε
    exact ⟨_,_,h.data_void hε⟩
  | rigid =>
    obtain ⟨c,U,h⟩ := hr.release d hd e he ε hε
    exact ⟨_,_,h.data hε⟩

end Milton.P8
