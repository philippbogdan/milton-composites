import Milton.P4.Pencil
import Milton.P4.Disk

/-!
A six by six linearization. On the right half-plane a Schur
complement identifies its zeros with singular conditional pencils.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius

variable {b t : ℝ} {s : Sample (Label b)} {z : ℂ}

abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ

def paired (i : Label b) : Mat × Mat := (i.W,i.D)

def linearize (b : ℝ) (q : Mat × Mat) : Six :=
  Matrix.fromBlocks (cpx q.1) (-(b:ℂ) • cpx q.2) 1 (-1)

def pencilDet (b : ℝ) (q : Mat × Mat) (z : ℂ) : ℂ :=
  (z • (1:Six) - linearize b q).det

theorem pencil_factors (b : ℝ) (q : Mat × Mat) :
    Factors 6 1 (pencilDet b q) := by
  unfold pencilDet
  simpa using matrix_factors (linearize b q)

theorem mean_pencil (s : Sample (Label b)) (z : ℂ) :
    s.E (pencil z) = z • (1:CMat) - cpx (s.E W) +
      ((b:ℂ) / (1+z)) • cpx (s.E D) := by
  unfold pencil
  rw [E_add, E_sub, E_const, E_zsmul, E_cpx, E_cpx]

theorem mean_pair (s : Sample (Label b)) : s.E paired = (s.E W,s.E D) := s.E_pair W D

theorem pencil_blocks (b : ℝ) (q : Mat × Mat) (z : ℂ) :
    z • (1:Six) - linearize b q =
    Matrix.fromBlocks (z • (1:CMat) - cpx q.1) ((b:ℂ) • cpx q.2)
      (-1) ((1+z) • (1:CMat)) := by
  ext j k
  cases j <;> cases k <;> simp [linearize, Matrix.one_apply, add_comm]
  split <;> simp_all

theorem pencil_schur (b : ℝ) (q : Mat × Mat) (hz : 0 < z.re) :
    pencilDet b q z = (1+z)^3 *
      (z • (1:CMat) - cpx q.1 + ((b:ℂ)/(1+z)) • cpx q.2).det := by
  have hn := one_add_ne hz
  let _ : Invertible ((1+z) • (1:CMat)) :=
    ⟨(1+z)⁻¹ • (1:CMat), by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hn, one_smul, one_mul], by rw [Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ hn, one_smul, one_mul]⟩
  have he : ⅟((1+z) • (1:CMat)) = (1+z)⁻¹ • (1:CMat) := rfl
  rw [pencilDet, pencil_blocks, Matrix.det_fromBlocks₂₂, he, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one, mul_neg_one, sub_neg_eq_add, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, smul_smul, div_eq_mul_inv]

theorem pencil_mean_det (s : Sample (Label b)) (hz : 0 < z.re) :
    pencilDet b (s.E paired) z = (1+z)^3 * (s.E (pencil z)).det := by
  rw [mean_pair, pencil_schur _ _ hz, mean_pencil]

theorem pencil_label_det (i : Label b) (hz : 0 < z.re) :
    pencilDet b (paired i) z =
      ((1+z) • (z • (1:CMat) - cpx i.W) + (b:ℂ) • cpx i.D).det := by
  have he := Matrix.det_smul (z • (1:CMat) - cpx i.W + ((b:ℂ)/(1+z)) • cpx i.D) (1+z)
  rw [Fintype.card_fin, smul_add, smul_smul (1+z) ((b:ℂ)/(1+z)),
    mul_div_cancel₀ _ (one_add_ne hz)] at he
  rw [pencil_schur b _ hz]
  exact he.symm

theorem pencil_mean_probe (s : Sample (Label b)) (hz : 0 < z.re)
    (he : pencilDet b (s.E paired) z = 0) :
    ∃ w : CMat, ‖w‖ = 1 ∧ s.E (pencil z) * w = 0 := by
  rw [pencil_mean_det _ hz] at he
  exact probe_exists _ ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (one_add_ne hz)))

theorem Balanced.pencil_start (h : Balanced t s) (hz : 0 < z.re) :
    pencilDet b (s.E paired) z ≠ 0 := by
  rw [pencil_mean_det _ hz, mean_pencil, h.w, h.d, map_zero, sub_zero, smul_zero, add_zero,
    Matrix.det_smul, Matrix.det_one]
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  exact mul_ne_zero (pow_ne_zero _ (one_add_ne hz)) (mul_ne_zero (pow_ne_zero _ hn) one_ne_zero)

theorem continuous_cpx : Continuous cpx := by
  have hi : Isometry cpx := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm, ← map_sub, norm_cpx, dist_eq_norm]
  exact hi.continuous

theorem linearize_continuous (b : ℝ) : Continuous (linearize b) := by
  apply continuous_matrix
  intro j k
  cases j <;> cases k <;> simp only [linearize, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, cpx_apply] <;> fun_prop

theorem pencil_family (b : ℝ) : Family 6 (fun _ => 1) (pencilDet b) := by
  have hc := linearize_continuous b
  refine ⟨?_, continuous_const, fun _ => zero_le_one, fun q _ => pencil_factors b q, ?_⟩
  · unfold pencilDet
    apply Continuous.matrix_det
    fun_prop
  · intro q h
    exact (one_ne_zero h).elim

end Milton.P4
