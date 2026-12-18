import Milton.P9.SelectAxes
import Milton.P9.Bars

/-! Choose a common basis change for a subspace of admissible stresses.
The transported basis spans precisely the transformed subspace, including
all combinations whose column sums or diagonal entries vanish. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds
open scoped Matrix

variable {d : ℕ} {A B : Mat d}

def stressSpace (hab : A*B = 1) (R : Submodule ℝ (V d)) : Submodule ℝ (V d) :=
  R.comap (stressEquiv hab).symm.toLinearEquiv.toLinearMap

theorem mem_stressSpace (hab : A*B = 1) (R : Submodule ℝ (V d)) (H : V d) :
    H ∈ R ↔ pullback Bᵀ H ∈ stressSpace hab R := by
  change H ∈ R ↔ (stressEquiv hab).symm (stressEquiv hab H) ∈ R
  rw [ContinuousLinearEquiv.symm_apply_apply]

def stressSpaceEquiv (hab : A*B = 1) (R : Submodule ℝ (V d)) :
    R ≃ₗ[ℝ] stressSpace hab R where
  toFun S := ⟨stressEquiv hab S,(mem_stressSpace hab R S).mp S.property⟩
  invFun T := ⟨(stressEquiv hab).symm T,T.property⟩
  left_inv S := Subtype.ext ((stressEquiv hab).symm_apply_apply S)
  right_inv T := Subtype.ext ((stressEquiv hab).apply_symm_apply T)
  map_add' S H := Subtype.ext (map_add (stressEquiv hab) S.val H.val)
  map_smul' a S := Subtype.ext (map_smul (stressEquiv hab) a S.val)

theorem stressSpace_ne_bot (hab : A*B = 1) {R : Submodule ℝ (V d)} (hR : R ≠ ⊥) :
    stressSpace hab R ≠ ⊥ := by
  intro h
  apply hR
  apply le_antisymm _ bot_le
  intro H hH
  have h' := (mem_stressSpace hab R H).mp hH
  rw [h] at h'
  change pullback Bᵀ H = 0 at h'
  change H = 0
  apply (stressEquiv hab).injective
  rw [map_zero]
  exact h'

/-- The spatial geometric input concerns only a basis in selected axes. -/
def SpatialBars (d : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] {R : Submodule ℝ (V d)}, R ≠ ⊥ →
    ∀ S : Module.Basis κ ℝ R, (∀ i j, (S i).val.val (j,j) ≠ 0 ∧
      (∑ k, (S i).val.val (k,j)) ≠ 0) → BarsAvailable R

theorem spatial_axes (hd : 2 ≤ d) (h : SpatialBars d) (R : Submodule ℝ (V d))
    (hR : R ≠ ⊥) :
    ∃ (A B : Mat d) (hab : A*B = 1), BarsAvailable (stressSpace hab R) := by
  let S := Module.finBasis ℝ R
  have hs (i) : (S i).val ≠ 0 := fun hi => S.ne_zero i (Subtype.ext hi)
  obtain ⟨A,B,hab,hb⟩ := selectAxes hd (fun i => (S i).val) hs
  refine ⟨A,B,hab,h (stressSpace_ne_bot hab hR) (S.map (stressSpaceEquiv hab R)) ?_⟩
  intro i j
  rw [Module.Basis.map_apply]
  exact hb i j

end Milton.P9
