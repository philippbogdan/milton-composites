import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Quadratic costs with a linear space of trials in a Hilbert space. Only
the orthogonal projection needs to exist. The original trial space can
fail to be closed, as happens for restrictions to a singular phase.
-/

noncomputable section
namespace Milton.P8

open Set
open scoped InnerProductSpace

variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Squared distance to a possibly nonclosed linear space of corrections. -/
theorem projection_glb (W : Submodule ℝ E) (x : E) :
    IsGLB {r : ℝ | ∃ w ∈ W, r = ‖x + w‖ ^ 2} (‖Wᗮ.starProjection x‖ ^ 2) := by
  let y := Wᗮ.starProjection x
  have hy : y ∈ Wᗮ := by
    exact Wᗮ.starProjection_apply_mem x
  have hd : x - y ∈ Wᗮᗮ := by
    exact Submodule.sub_starProjection_mem_orthogonal x
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    have ho : ⟪y,(x-y)+w⟫_ℝ = 0 := by
      rw [inner_add_right, (Wᗮ.mem_orthogonal _).mp hd _ hy,
        real_inner_comm w y, (W.mem_orthogonal _).mp hy _ hw, add_zero]
    change ‖y‖ ^ 2 ≤ ‖x + w‖ ^ 2
    calc
      _ ≤ ‖y‖ ^ 2 + ‖(x-y)+w‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖y + ((x-y)+w)‖ ^ 2 := by
        simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho).symm
      _ = _ := by rw [← add_assoc, add_sub_cancel]
  · intro a ha
    have hW : (W : Set E) ⊆ {z : E | a ≤ ‖x - z‖ ^ 2} := by
      intro w hw
      exact ha ⟨-w, W.neg_mem hw, by rw [sub_eq_add_neg]⟩
    have hcl : IsClosed {z : E | a ≤ ‖x - z‖ ^ 2} :=
      isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.pow 2)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hd
    have hb := closure_minimal hW hcl (show x - y ∈ closure (W : Set E) from hd)
    change a ≤ ‖x - (x - y)‖ ^ 2 at hb
    rw [sub_sub_cancel] at hb
    exact hb

/-- A single self-adjoint map represents the infimum for every right-hand side. -/
theorem projected_response (T : U →L[ℝ] E) (W : Submodule ℝ E) :
    ∃ A : U →L[ℝ] U, (∀ F H, ⟪F,A H⟫_ℝ = ⟪A F,H⟫_ℝ) ∧
      ∀ F, IsGLB {r : ℝ | ∃ w ∈ W, r = ‖T F + w‖ ^ 2} ⟪F,A F⟫_ℝ := by
  let B := Wᗮ.starProjection.comp T
  refine ⟨(ContinuousLinearMap.adjoint B).comp B, ?_, ?_⟩
  · intro F H
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
  · intro F
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact projection_glb W (T F)

end Milton.P8
