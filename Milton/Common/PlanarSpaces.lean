import Milton.Common.Loads

/-! The two nontrivial proper dimensions in the planar load space.
Shared with the rigid and porous constructions. The proof follows
Milton.P8.RigidTwo and RigidSpaces. -/
noncomputable section
namespace Milton.Elastic
open Module Submodule
open scoped InnerProductSpace

variable {d : ℕ}

private theorem nonzero_member {R : Submodule ℝ (V d)} (h : R ≠ ⊥) :
    ∃ e ∈ R, e ≠ 0 := by
  by_contra! he
  apply h
  apply le_antisymm _ bot_le
  intro x hx
  rw [he x hx]
  exact Submodule.zero_mem _

theorem plane_line_or_perp (R : Submodule ℝ (V 2)) (hb : R ≠ ⊥)
    (ht : R ≠ ⊤) :
    (∃ e, R = span ℝ {e}) ∨ (∃ e, e ≠ 0 ∧ R = (span ℝ {e})ᗮ) := by
  obtain ⟨x,hx,hx'⟩ := nonzero_member hb
  have hne : Rᗮ ≠ ⊥ := fun h => ht (orthogonal_eq_bot_iff.mp h)
  obtain ⟨y,hy,hy'⟩ := nonzero_member hne
  by_cases h : R = span ℝ {x}
  · exact Or.inl ⟨x,h⟩
  have h₁ : span ℝ {x} < R :=
    lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (Ne.symm h)
  have h₂ : Rᗮ = span ℝ {y} := by
    by_contra hn
    have h₃ : span ℝ {y} < Rᗮ :=
      lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)) (Ne.symm hn)
    have ha := Submodule.finrank_lt_finrank_of_lt h₁
    have hb := Submodule.finrank_lt_finrank_of_lt h₃
    have hc := R.finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hx'] at ha
    rw [finrank_span_singleton hy'] at hb
    have hdim : finrank ℝ (V 2) = 3 := Milton.Bounds.finrank_V (Or.inl rfl)
    rw [hdim] at hc
    omega
  exact Or.inr ⟨y,hy',by rw [← h₂, Submodule.orthogonal_orthogonal]⟩

end Milton.Elastic
