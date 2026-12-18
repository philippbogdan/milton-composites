import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Matrix norms and signed areas. Columns correspond to the three loadings.
The norm throughout is Frobenius.
-/
noncomputable section
namespace Milton.P4

open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev CMat := Matrix (Fin 3) (Fin 3) ℂ

variable {𝕜 : Type} [SeminormedAddCommGroup 𝕜]

theorem mnorm_sq (A : Matrix (Fin 3) (Fin 3) 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_ofNat]
  · positivity

theorem entry_le (A : Matrix (Fin 3) (Fin 3) 𝕜) (i j : Fin 3) :
    ‖A i j‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mnorm_sq]
  refine le_trans (b := ∑ k, ‖A i k‖^2) ?_ ?_
  · exact Finset.single_le_sum (f := fun k => ‖A i k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  · exact Finset.single_le_sum (f := fun k => ∑ l, ‖A k l‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)

theorem trace_le (A : Matrix (Fin 3) (Fin 3) 𝕜) : ‖A.trace‖ ≤ 3 * ‖A‖ := by
  unfold trace
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ _i : Fin 3, ‖A‖ := Finset.sum_le_sum (fun i _ => entry_le A i i)
    _ = _ := by simp

theorem unit_norm : ‖(1:Mat)‖^2 = 3 := by
  rw [mnorm_sq]
  norm_num [Fin.sum_univ_succ, Matrix.one_apply]

theorem unit_norm_le : ‖(1:Mat)‖ ≤ 2 := by
  nlinarith [unit_norm]

/-- Euclidean pairing on all nine entries. -/
def dot (A B : Mat) : ℝ := (Aᵀ * B).trace

variable (A B C : Mat) (a : ℝ)

theorem dot_comm : dot A B = dot B A := by
  unfold dot
  rw [← trace_transpose, transpose_mul, transpose_transpose]

theorem dot_self : dot A A = ‖A‖^2 := by
  rw [mnorm_sq, Finset.sum_comm]
  simp [dot, trace, Matrix.mul_apply, Real.norm_eq_abs, sq]

@[simp] theorem dot_one : dot A 1 = A.trace := by simp [dot]
@[simp] theorem one_dot : dot 1 A = A.trace := by simp [dot]
@[simp] theorem dot_zero : dot A 0 = 0 := by simp [dot]
@[simp] theorem zero_dot : dot 0 A = 0 := by simp [dot]

theorem dot_add : dot A (B+C) = dot A B + dot A C := by
  simp [dot, mul_add]

theorem add_dot : dot (A+B) C = dot A C + dot B C := by
  simp [dot, add_mul]

theorem dot_sub : dot A (B-C) = dot A B - dot A C := by
  simp [dot, mul_sub]

theorem sub_dot : dot (A-B) C = dot A C - dot B C := by
  simp [dot, sub_mul]

theorem dot_smul : dot A (a • B) = a * dot A B := by
  simp [dot]

theorem smul_dot : dot (a • A) B = a * dot A B := by
  simp [dot]

theorem mnorm_sub : ‖A-B‖^2 = ‖A‖^2 - 2 * dot A B + ‖B‖^2 := by
  rw [← dot_self, sub_dot, dot_sub, dot_sub, dot_self, dot_self, dot_comm B A]
  ring

theorem mnorm_add : ‖A+B‖^2 = ‖A‖^2 + 2 * dot A B + ‖B‖^2 := by
  rw [← dot_self, add_dot, dot_add, dot_add, dot_self, dot_self, dot_comm B A]
  ring

theorem mnorm_smul : ‖a • A‖^2 = a^2 * ‖A‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem abs_dot : |dot A B| ≤ ‖A‖ * ‖B‖ := by
  by_cases h : ‖B‖ = 0
  · simp [norm_eq_zero.mp h]
  have hp := sq_pos_of_ne_zero h
  have hh := sq_nonneg ‖‖B‖^2 • A - dot A B • B‖
  rw [mnorm_sub, mnorm_smul, mnorm_smul, smul_dot, dot_smul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- Sum of principal second minors. -/
def area (A : Mat) : ℝ := (A.trace^2 - (A*A).trace) / 2

@[simp] theorem area_zero : area 0 = 0 := by simp [area]

theorem area_one (u v : Vec) : area (vecMulVec u v) = 0 := by
  simp only [area, trace_vecMulVec, vecMulVec_mul_vecMulVec, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v u]
  ring

theorem area_mix (h : area (A - B) = 0) :
    area (a • A + (1-a) • B) = a * area A + (1-a) * area B := by
  simp only [area, sub_mul, mul_sub, add_mul, mul_add, trace_sub, trace_add,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul] at h ⊢
  linear_combination (a^2-a) * h

theorem area_eq :
    ‖A‖^2 + 2 * area A = A.trace^2 + ‖A - Aᵀ‖^2 / 2 := by
  rw [mnorm_sub, frobenius_norm_transpose]
  have h : dot A Aᵀ = (A*A).trace := by
    unfold dot
    rw [← transpose_mul, trace_transpose]
  rw [h]
  unfold area
  ring

theorem neg_area_le : -area A ≤ ‖A‖^2 := by
  linarith [area_eq A, sq_nonneg A.trace, sq_nonneg ‖A - Aᵀ‖, sq_nonneg ‖A‖]

end Milton.P4
