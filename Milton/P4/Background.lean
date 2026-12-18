import Milton.P4.ProfileDerivatives
import Milton.P4.ProfileLower
import Milton.P4.Schur
import Milton.P4.Design

/-!
# Global quartic lower bound for the background matrix
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Potential

private theorem norm_fourth (z : Vec) :
    ‖z‖^4 ≤ (z 0)^4+(z 1)^4+(z 2)^4 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖)
    Finset.univ_nonempty
  have hn : ‖z‖ ≤ ‖z i‖ := (pi_norm_le_iff_of_nonempty z).mpr
    fun j => hi j (Finset.mem_univ _)
  have h := pow_le_pow_left₀ (norm_nonneg _) hn 4
  rw [Real.norm_eq_abs,show 4 = 2*2 by rfl,pow_mul |z i|,sq_abs,← pow_mul] at h
  refine h.trans ?_
  change (z i)^4 ≤ _
  have h₀ : 0 ≤ (z 0)^4 := by positivity
  have h₁ : 0 ≤ (z 1)^4 := by positivity
  have h₂ : 0 ≤ (z 2)^4 := by positivity
  fin_cases i <;> norm_num <;> linarith

theorem matrix_lower {z : Vec} (hz : z ∈ cube) :
    Lower (gradientMatrix potential z) (c^2/320 * ‖z‖^4) := by
  have h (i) : |z i| ≤ 1 := abs_le.mpr ⟨hz.1 i,hz.2 i⟩
  have hn : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonempty z).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact h i
  have hk : |c| = c := abs_of_pos c_pos
  have hm : |-c| = c := by rw [abs_neg,hk]
  have hv {k y : ℝ} (hkc : |k| = c) (hy : |y| ≤ 1) :
      |mixedEntry k (z 0) y| ≤ 1/2 :=
    (mixedEntry_bounds hkc (h 0) hy).trans
      ((mul_le_of_le_one_right (mul_nonneg (by norm_num) c_pos.le) hy).trans
        (by linarith [c_small]))
  have hp : c^2/40 ≤ 1 := by norm_num [c]
  have h₁ : c^2/40 * ‖z‖^4 ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hn)).trans hp
  have h₂ : c^2/40 * ‖z‖^4 ≤ R'' (z 0) + contribution c (z 0) (z 1) +
      contribution (-c) (z 0) (z 2) := by
    refine (mul_le_mul_of_nonneg_left (norm_fourth z) (by positivity)).trans ?_
    have h₃ : c^2/40 ≤ 3/4 := by norm_num [c]
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (z 0)^4 by positivity),
      (R''_bounds (h 0)).1, contribution_lower hk (h 0) (h 1), contribution_lower hm (h 0) (h 2)]
  rw [gradientMatrix,hess_potential,show c^2/320 * ‖z‖^4 = c^2/40 * ‖z‖^4 / 8 by ring]
  apply lower_first (by positivity) h₁
    (transverseEntry_bounds hk (h 0) (h 1)).1
    (transverseEntry_bounds hm (h 0) (h 2)).1 (hv hk (h 1)) (hv hm (h 2))
  unfold contribution at h₂
  linarith only [h₂]

end Milton.P4.Patch.Profile
