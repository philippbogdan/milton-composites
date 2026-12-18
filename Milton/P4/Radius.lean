import Milton.P4.EigenW

/-! A separated circle gives a uniform residual for the W pencil. -/
noncomputable section
namespace Milton.P4

open Matrix Label
open scoped Matrix.Norms.Frobenius

variable {b : ℝ}

theorem det_sing_diagonal {v : Fin 3 → ℂ} {k} (hk : v k = 0) :
    (Matrix.diagonal v).det = 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ k) hk

theorem norm_diagonal_mul (v : Fin 3 → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ j, d ≤ ‖v j‖) (w : CMat) :
    d * ‖w‖ ≤ ‖Matrix.diagonal v * w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, mnorm_sq, mnorm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Matrix.diagonal_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (hv _) _) (sq_nonneg _)

namespace Label

variable (i : Label b)

theorem W_shift (z : ℂ) :
    z • (1:CMat) - cpx i.W =
    i.basisW * Matrix.diagonal (fun j => z - (i.eig j:ℂ)) * i.basisWᴴ := by
  have h : z • (1:CMat) = Matrix.diagonal (fun _ => z) := by
    ext k j
    by_cases hk : k = j <;> simp [hk]
  rw [← Matrix.diagonal_sub, ← h, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, basisW_adj, W_decomp]
  rfl

theorem high_probe (hh : 0 < i.high) :
    ∃ w : CMat, ‖w‖ = 1 ∧ ((i.high:ℂ) • (1:CMat) - cpx i.W) * w = 0 := by
  obtain ⟨k,hk⟩ := i.eig_high hh
  apply probe_exists
  rw [i.W_shift, Matrix.det_mul, Matrix.det_mul, det_sing_diagonal (k := k)
    (by rw [hk, sub_self]), mul_zero, zero_mul]

theorem W_distance {z : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hz : ∀ j, d ≤ ‖z - (i.eig j:ℂ)‖) (w : CMat) (hw : ‖w‖ = 1) :
    d ≤ ‖(z • (1:CMat) - cpx i.W) * w‖ := by
  rw [i.W_shift, Matrix.mul_assoc, Matrix.mul_assoc, norm_unitary_left i.adj_basisW]
  have h := norm_diagonal_mul _ hd hz (i.basisWᴴ * w)
  rw [norm_unitary_left (by rw [conjTranspose_conjTranspose, i.basisW_adj]), hw, mul_one] at h
  exact h

end Label
end Milton.P4
