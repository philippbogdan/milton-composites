import Milton.P4.Design
import Mathlib.Tactic.FinCases

/-!
Change of the stress under a perturbation of the Hessian. The
constant is for Frobenius norms, including the scalar part.
-/
noncomputable section
namespace Milton.P4.Patch
open Matrix Potential
open scoped Matrix.Norms.Frobenius

theorem adjugate_change {A B : Milton.P4.Mat} {M : ℝ}
    (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) :
    ‖A.adjugate - B.adjugate‖ ≤ 12*M*‖A-B‖ := by
  have hM := (norm_nonneg A).trans ha
  have hp (i j k l : Fin 3) :
      ‖A i j*A k l - B i j*B k l‖ ≤ 2*M*‖A-B‖ := by
    rw [show A i j*A k l - B i j*B k l =
      A i j * (A k l - B k l) + (A i j - B i j)*B k l by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul ((entry_le A i j).trans ha) (entry_le (A-B) k l)
      (norm_nonneg _) hM
    have h₂ := mul_le_mul (entry_le (A-B) i j) ((entry_le B k l).trans hb)
      (norm_nonneg _) (norm_nonneg _)
    simp only [Matrix.sub_apply] at h₁ h₂
    linarith
  have hs (i j k l m n o p : Fin 3) :
      ‖A i j*A k l - A m n*A o p - (B i j*B k l - B m n*B o p)‖ ≤ 4*M*‖A-B‖ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith only [hp i j k l, hp m n o p])
  have ht (i j k l m n o p : Fin 3) :
      ‖-(A i j*A k l) + A m n*A o p - (-(B i j*B k l) + B m n*B o p)‖ ≤ 4*M*‖A-B‖ := by
    rw [add_comm (-(A i j*A k l)), add_comm (-(B i j*B k l)), ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hs m n o p i j k l
  have he (i j : Fin 3) : ‖(A.adjugate - B.adjugate) i j‖ ≤ 4*M*‖A-B‖ := by
    rw [Matrix.sub_apply, Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j
    · exact hs 1 1 2 2 1 2 2 1
    · exact ht 0 1 2 2 0 2 2 1
    · exact hs 0 1 1 2 0 2 1 1
    · exact ht 1 0 2 2 1 2 2 0
    · exact hs 0 0 2 2 0 2 2 0
    · exact ht 0 0 1 2 0 2 1 0
    · exact hs 1 0 2 1 1 1 2 0
    · exact ht 0 0 2 1 0 1 2 0
    · exact hs 0 0 1 1 0 1 1 0
  apply le_of_sq_le_sq _ (by positivity)
  rw [mnorm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (4*M*‖A-B‖)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (he i j) _
    _ = _ := by simp; ring

theorem stress_hess (α : ℝ) (f : Vec → ℝ) (z : Vec) :
    stress α (gradientMatrix f z) = α • (1:Milton.P4.Mat) - (hess f z).adjugate := by
  rw [stress, gradientMatrix, add_sub_cancel_left]

theorem stress_change {f g : Vec → ℝ} {z : Vec} {M : ℝ}
    (ha : ‖hess f z‖ ≤ M) (hb : ‖hess g z‖ ≤ M) (α β : ℝ) :
    ‖stress α (gradientMatrix f z) - stress β (gradientMatrix g z)‖ ≤
      2*|α-β| + 12*M*‖hess f z - hess g z‖ := by
  rw [stress_hess, stress_hess, sub_sub_sub_comm, ← sub_smul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (adjugate_change ha hb))
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right unit_norm_le (abs_nonneg _)

end Milton.P4.Patch
