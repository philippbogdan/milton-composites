import Milton.P4.Blend

/-! Bounds for the positive cubic through its zero level. -/

noncomputable section
namespace Milton.P4.Patch
open Potential Matrix
open scoped Matrix.Norms.Frobenius

theorem lift_bounds {q : Vec → ℝ} {x : Vec} {C r : ℝ}
    (hq : ContDiff ℝ 2 q) (hc : 1 ≤ C) (hr : 0 ≤ r)
    (h₀ : |q x| ≤ C*r^2) (h₁ : ‖fderiv ℝ q x‖ ≤ C*r) (h₂ : ‖hess q x‖ ≤ C) :
    |lift q x| ≤ 32*C^3*r^6 ∧ ‖fderiv ℝ (lift q) x‖ ≤ 32*C^3*r^5 ∧
    ‖hess (lift q) x‖ ≤ 32*C^3*r^4 ∧ ‖hess (lift q) x‖ ≤ 32*C^2*r^2*max (q x) 0 := by
  have hC : 0 ≤ C := by linarith
  let t := max (q x) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hb : t ≤ C*r^2 := max_le ((le_abs_self _).trans h₀) (by positivity)
  have hsq := pow_le_pow_left₀ ht hb 2
  have hh : ‖hess (lift q) x‖ ≤ 32*C^2*r^2*t := by
    rw [lift_hess hq]
    refine (norm_add_le _ _).trans ?_
    change ‖(3*t^2) • hess q x‖ +
      ‖(6*t) • vecMulVec (gradVec q x) (gradVec q x)‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 3*t^2), abs_of_nonneg (by positivity : 0 ≤ 6*t)]
    have he : ‖vecMulVec (gradVec q x) (gradVec q x)‖ ≤ 3*(C*r*(C*r)) :=
      (gradVec_outer q q x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h₁ h₁ (norm_nonneg _) (by positivity)) (by norm_num))
    calc
      _ ≤ 3*(t*(C*r^2))*C + 6*t*(3*(C*r*(C*r))) :=
        add_le_add (mul_le_mul (by rw [sq]; gcongr) h₂ (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left he (by positivity))
      _ = 21*C^2*r^2*t := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨?_,?_,?_,hh⟩
  · change |t^3| ≤ _
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (C*r^2)^3 := pow_le_pow_left₀ ht hb 3
      _ = 1*C^3*r^6 := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [lift_deriv hq, norm_smul, Real.norm_eq_abs]
    change |3*t^2| * _ ≤ _
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 3*(C*r^2)^2*(C*r) := mul_le_mul
        (mul_le_mul_of_nonneg_left hsq (by norm_num)) h₁ (norm_nonneg _) (by positivity)
      _ = 3*C^3*r^5 := by ring
      _ ≤ _ := by gcongr; norm_num
  · exact hh.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 32*C^2*r^2)).trans_eq
      (by ring))

end Milton.P4.Patch
