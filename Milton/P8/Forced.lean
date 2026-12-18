import Milton.P8.DualRange
import Milton.P8.Regression

/-! Zero infima of the cell energies on a subspace force the mean of
every supported stress into its orthogonal complement. No displacement
minimizer is needed. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory
variable {d : ℕ}

theorem forced_of_inf {R : Submodule ℝ (V d)} {c : Cell d}
    (h : ∀ E ∈ Rᗮ, ∀ δ : ℝ, 0 < δ → ∃ z, strain c E z ∧
      (∫ x in c.solid, ‖z x‖ ^ 2 ∂c.avg) ≤ δ) :
    ∀ H y, dual c .void H y → H ∈ R := by
  intro H y hy
  obtain ⟨A,hA⟩ := response_exists c .void pd_id
  have hp := response_psd pd_id hA
  rw [← Submodule.orthogonal_orthogonal R, Submodule.mem_orthogonal]
  intro E hE
  apply dual_kernel_orthogonal pd_id hA hy
  rw [← quad_eq_zero_iff hp]
  refine le_antisymm ?_ (hp.2 E)
  by_contra! hq
  obtain ⟨z,hz,he⟩ := h E hE (quad A E / 2) (half_pos hq)
  have hu := (hA.2 E).1 ⟨z,hz,rfl⟩
  simp only [energy, quad, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hu
  change quad A E ≤ _ at hu
  linarith

end Milton.P8
