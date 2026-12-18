import Milton.Companion.P8.Continue
import Milton.P8.Isotropic
import Milton.P8.Jump
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! In the plane the linear cofactor is an isometric involution.
Its quadratic form is twice the determinant. On the symbols of a
strain fluctuation it is nonpositive, and on those of equilibrated
stress it vanishes. -/

noncomputable section
namespace Milton.P8.Sheet
open Milton.Elastic
open scoped InnerProductSpace

def J : Tensor 2 := iso 2 (1/2) (-1/2)

theorem J_apply (F : V 2) : J F = trace F • eye 2 - F := by
  unfold J
  rw [iso_apply]
  norm_num
  abel

theorem J_cofactor : planarCofactor J := by
  intro F i j
  rw [J_apply]
  change trace F * (eye 2).val (i,j) - F.val (i,j) = _
  simp only [eye_apply, mul_ite, mul_one, mul_zero]

theorem J_self : selfAdj J := (iso_isotropic _ _ _).1

theorem J_twice (F : V 2) : J (J F) = F := by
  unfold J
  rw [iso_comp_apply (by decide),iso_apply]
  norm_num

theorem J_norm (F : V 2) : ‖J F‖ = ‖F‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (J F)),← Real.sqrt_sq (norm_nonneg F),
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← J_self,J_twice]

theorem quad_J (F : V 2) :
    quad J F = 2 * (F.val (0,0) * F.val (1,1) - F.val (0,1)^2) := by
  rw [quad,J_apply,inner_sub_right,v_inner_smul_right,inner_eye,inner_eq_sum]
  simp only [trace,Fin.sum_univ_two,F.property 1 0]
  ring

theorem J_strain {n : X 2} {F : V 2} (h : F ∈ strainJump n) : quad J F ≤ 0 := by
  obtain ⟨a,ha⟩ := h
  rw [quad_J,ha,ha,ha]
  nlinarith [sq_nonneg (a 0 * n 1 - n 0 * a 1)]

theorem J_stress {n : X 2} {F : V 2} (hn : n ≠ 0)
    (h : F ∈ (strainJump n)ᗮ) : quad J F = 0 := by
  have hk := (mem_orthogonal_strainJump n F).mp h
  have h0 := hk 0
  have h1 := hk 1
  simp only [Fin.sum_univ_two,F.property 1 0] at h0 h1
  suffices ∀ i, quad J F * n i = 0 by
    by_contra hb
    apply hn
    funext i
    exact (mul_eq_zero.mp (this i)).resolve_left hb
  intro i
  rw [quad_J]
  fin_cases i
  · change _ * n 0 = _
    linear_combination 2 * F.val (1,1) * h0 - 2 * F.val (0,1) * h1
  · change _ * n 1 = _
    linear_combination 2 * F.val (0,0) * h1 - 2 * F.val (0,1) * h0

end Milton.P8.Sheet
