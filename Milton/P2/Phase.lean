import Milton.P2.Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Admissibility of the two fixed phases. -/
noncomputable section
namespace Milton.Planar
open Milton.Transport

/-- The flux law with a symmetric coupling between the two active entries. -/
def flux (M : ℝ) (i : Bool) : X 2 2 →ₗ[ℝ] X 2 2 where
  toFun F :=
    ![![F 0 0 + (if i then t else 0) * F 1 1, M * F 0 1],
      ![M * F 1 0, F 1 1 + (if i then t else 0) * F 0 0]]
  map_add' F H := by
    funext j l
    cases i <;> fin_cases j <;> fin_cases l <;> simp <;> ring
  map_smul' c F := by
    funext j l
    cases i <;> fin_cases j <;> fin_cases l <;> simp <;> ring

theorem flux_symm (M : ℝ) (i : Bool) (F H : X 2 2) :
    dot F (flux M i H) = dot (flux M i F) H := by
  cases i <;> simp [dot, Fin.sum_univ_two, flux] <;> ring

theorem phase_eq_dot (M : ℝ) (i : Bool) (F : X 2 2) :
    phase M i F = dot F (flux M i F) := by
  cases i <;> simp [dot, Fin.sum_univ_two, flux, phase] <;> ring

theorem phase_half {M : ℝ} (hM : 1 ≤ M) (i : Bool) (F : X 2 2) :
    ((F 0 0)^2 + (F 0 1)^2 + (F 1 0)^2 + (F 1 1)^2) / 2 ≤ phase M i F := by
  have h := mul_le_mul_of_nonneg_right hM (add_nonneg (sq_nonneg (F 0 1)) (sq_nonneg (F 1 0)))
  cases i <;> norm_num [phase, t] <;>
    nlinarith only [h, sq_nonneg (F 0 0 + F 1 1), sq_nonneg (F 0 0),
      sq_nonneg (F 1 1), sq_nonneg (F 0 1), sq_nonneg (F 1 0)]

theorem phase_nonneg {M : ℝ} (hM : 1 ≤ M) (i : Bool) (F : X 2 2) :
    0 ≤ phase M i F := by
  apply le_trans _ (phase_half hM i F)
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)) (by norm_num)

theorem phase_PD {M : ℝ} (hM : 1 ≤ M) (i : Bool) : PD (phase M i) := by
  refine ⟨⟨flux M i, flux_symm M i, phase_eq_dot M i⟩, ?_⟩
  intro F hF
  by_contra! h
  have h₀ := (phase_half hM i F).trans h
  apply hF
  funext j l
  fin_cases j <;> fin_cases l <;> change _ = (0 : ℝ) <;>
    apply eq_zero_of_pow_eq_zero (n := 2) <;>
    norm_num <;> nlinarith only [h₀, sq_nonneg (F 0 0), sq_nonneg (F 0 1),
      sq_nonneg (F 1 0), sq_nonneg (F 1 1)]

end Milton.Planar
