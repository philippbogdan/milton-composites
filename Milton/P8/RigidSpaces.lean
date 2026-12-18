import Milton.P8.RigidQuadratic
import Milton.P8.Tensor

/-!
In three dimensions every forbidden reading can be imposed by a hub
on a single common lattice. A finite spanning family suffices. Add one
fixed good reading to each exceptional basis vector and retain it as a
separate equation.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ}

theorem nonzero_member {R : Submodule ℝ (V d)} (h : R ≠ ⊥) :
    ∃ e ∈ R, e ≠ 0 := by
  by_contra! he
  apply h
  apply le_antisymm _ bot_le
  intro x hx
  rw [he x hx]
  exact Submodule.zero_mem _

theorem separate_by_basis (R : Submodule ℝ (V d)) (H : V d)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ Rᗮ)) ℝ Rᗮ)
    (h : ∀ i, ⟪(b i).val,H⟫_ℝ = 0) : H ∈ R := by
  have hm : H ∈ Rᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    let z : Rᗮ := ⟨x,hx⟩
    have he := congrArg (fun a : Rᗮ => a.val) (b.sum_repr z)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at he
    change ⟪z.val,H⟫_ℝ = 0
    rw [← he, sum_inner]
    simp only [v_inner_smul_left, h, mul_zero, Finset.sum_const_zero]
  rwa [Submodule.orthogonal_orthogonal] at hm

theorem simultaneous_space (R : Submodule ℝ (V 3)) (ht : R ≠ ⊤) :
    ∃ (L : Lattice 3) (k : ℕ) (E : Fin k → V 3), (∀ i, goodThree L (E i)) ∧
      ∀ H, H ∈ R ↔ ∀ i, ⟪E i,H⟫_ℝ = 0 := by
  classical
  have hne : Rᗮ ≠ ⊥ := fun he => ht (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨e,hm,he⟩ := nonzero_member hne
  obtain ⟨L,hL⟩ := lattice_space he
  let m := Module.finrank ℝ Rᗮ
  let b := stdOrthonormalBasis ℝ Rᗮ
  let v := fun i : Fin m => (b i).val
  let w := fun i => if goodThree L (v i) then v i else v i + e
  have hw (i) : w i ∈ Rᗮ ∧ goodThree L (w i) := by
    have hi : v i ∈ Rᗮ := (b i).property
    by_cases h : goodThree L (v i)
    · rw [show w i = v i from ite_eq_left h]
      exact ⟨hi,h⟩
    · rw [show w i = v i + e from ite_eq_right h]
      refine ⟨Rᗮ.add_mem hi hm,?_⟩
      unfold goodThree at h ⊢
      rw [column_add,column_add,Pi.add_apply,Pi.add_apply,not_ne_iff.mp h]
      exact fun heq => hL (add_left_cancel heq)
  let E : Fin (m+1) → V 3 := Fin.cases e w
  have hE (i) : E i ∈ Rᗮ ∧ goodThree L (E i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hm,hL⟩
    · simpa only [E,Fin.cases_succ] using hw j
  refine ⟨L,m+1,E,fun i => (hE i).2,fun H => ⟨?_,?_⟩⟩
  · intro h i
    rw [real_inner_comm]
    exact (R.mem_orthogonal _).mp (hE i).1 H h
  · intro h
    apply separate_by_basis R H b
    intro i
    have h₀ : ⟪e,H⟫_ℝ = 0 := h 0
    have hi : ⟪w i,H⟫_ℝ = 0 := by simpa only [E,Fin.cases_succ] using h i.succ
    change ⟪v i,H⟫_ℝ = 0
    by_cases hk : goodThree L (v i)
    · rwa [show w i = v i from ite_eq_left hk] at hi
    · rwa [show w i = v i + e from ite_eq_right hk,inner_add_left,h₀,add_zero] at hi

end Milton.P8.Rigid.Algebra
