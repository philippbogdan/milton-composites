import Milton.P4.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
Square matrices suffice as complex probes. A matrix with zero
determinant annihilates a probe of unit Frobenius norm.
-/
noncomputable section
namespace Milton.P4
open Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate

def cpx : Mat →+* CMat := Complex.ofRealHom.mapMatrix

@[simp] theorem cpx_apply (A : Mat) (i j : Fin 3) : cpx A i j = (A i j : ℂ) := rfl

theorem cpx_smul (r : ℝ) (A : Mat) : cpx (r • A) = (r:ℂ) • cpx A := by
  ext i j
  simp

theorem cpx_smul_real (r : ℝ) (A : Mat) : cpx (r • A) = r • cpx A := by
  rw [cpx_smul, Complex.coe_smul]

theorem cpx_adj (A : Mat) : (cpx A)ᴴ = cpx Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

@[simp] theorem norm_cpx (A : Mat) : ‖cpx A‖ = ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, cpx_apply, Complex.norm_real]

theorem cunit_norm_le : ‖(1:CMat)‖ ≤ 2 := by
  simpa only [map_one] using (norm_cpx 1).le.trans unit_norm_le

/-- Hermitian pairing, conjugate-linear in the first argument. -/
def ip (A B : CMat) : ℂ := (Aᴴ * B).trace

variable (A B C : CMat) (z : ℂ)

theorem ip_comm : ip B A = conj (ip A B) := by
  unfold ip
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

theorem ip_add : ip A (B+C) = ip A B + ip A C := by simp [ip, mul_add]

theorem add_ip : ip (A+B) C = ip A C + ip B C := by simp [ip, add_mul]

theorem ip_sub : ip A (B-C) = ip A B - ip A C := by simp [ip, mul_sub]

theorem sub_ip : ip (A-B) C = ip A C - ip B C := by simp [ip, sub_mul]

theorem ip_smul : ip A (z • B) = z * ip A B := by simp [ip]

theorem smul_ip : ip (z • A) B = conj z * ip A B := by simp [ip]

theorem ip_smul_real (r : ℝ) : ip A (r • B) = r • ip A B := by simp [ip]

theorem smul_ip_real (r : ℝ) : ip (r • A) B = r • ip A B := by simp [ip]

@[simp] theorem ip_zero : ip A 0 = 0 := by simp [ip]
@[simp] theorem zero_ip : ip 0 A = 0 := by simp [ip]

theorem ip_self : ip A A = (‖A‖ ^ 2 : ℝ) := by
  rw [mnorm_sq, Finset.sum_comm]
  have hx (x : ℂ) : conj x * x = ↑(‖x‖^2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    hx, Complex.ofReal_sum]

@[simp] theorem ip_self_re : (ip A A).re = ‖A‖^2 := by rw [ip_self]; rfl

theorem ip_norm : ‖ip A B‖ ≤ 3 * (‖A‖ * ‖B‖) := by
  apply (trace_le (Aᴴ * B)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [frobenius_norm_conjTranspose] using frobenius_norm_mul Aᴴ B

theorem ip_abs : |(ip A B).re| ≤ 3 * (‖A‖ * ‖B‖) :=
  (Complex.abs_re_le_norm _).trans (ip_norm A B)

theorem ip_re_comm : (ip A B).re = (ip B A).re := by rw [ip_comm]; rfl

theorem csub_norm : ‖A-B‖^2 = ‖A‖^2 - 2 * (ip A B).re + ‖B‖^2 := by
  rw [← ip_self_re, sub_ip, ip_sub, ip_sub, Complex.sub_re,
    Complex.sub_re, Complex.sub_re, ip_re_comm B A, ip_self_re, ip_self_re]
  ring

theorem probe_exists (h : A.det = 0) : ∃ w : CMat, ‖w‖ = 1 ∧ A*w = 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let W : CMat := Matrix.replicateCol (Fin 3) v
  have hn : W ≠ 0 := by
    intro hW
    apply hv
    funext i
    exact congrArg (fun B : CMat => B i 0) hW
  have hw : A * W = 0 := by
    ext i j
    exact congrFun he i
  refine ⟨‖W‖⁻¹ • W, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [Matrix.mul_smul, hw, smul_zero]

theorem cnorm_of_entries {x : ℝ} (hx : 0 ≤ x) (h : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A‖ ≤ 3 * x := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mnorm_sq]
  have hu : ∑ i, ∑ j, ‖A i j‖^2 ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, x^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) _
  simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hu

theorem adj_norm : ‖A.adjugate‖ ≤ 6 * ‖A‖^2 := by
  have hx (a b : Fin 3) (c d : Fin 3) :
      ‖A a b * A c d‖ ≤ ‖A‖^2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (entry_le A a b) (entry_le A c d) (norm_nonneg _) (norm_nonneg _)
  have hs (i j k l m n o p : Fin 3) :
      ‖A i j*A k l - A m n*A o p‖ ≤ 2*‖A‖^2 :=
    (norm_sub_le _ _).trans (by linarith [hx i j k l, hx m n o p])
  have ha (i j k l m n o p : Fin 3) :
      ‖-(A i j*A k l) + A m n*A o p‖ ≤ 2*‖A‖^2 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact hs _ _ _ _ _ _ _ _
  rw [show (6:ℝ) * ‖A‖^2 = 3 * (2 * ‖A‖^2) by ring]
  apply cnorm_of_entries _ (by positivity)
  intro i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j
  · exact hs 1 1 2 2 1 2 2 1
  · exact ha 0 1 2 2 0 2 2 1
  · exact hs 0 1 1 2 0 2 1 1
  · exact ha 1 0 2 2 1 2 2 0
  · exact hs 0 0 2 2 0 2 2 0
  · exact ha 0 0 1 2 0 2 1 0
  · exact hs 1 0 2 1 1 1 2 0
  · exact ha 0 0 2 1 0 1 2 0
  · exact hs 0 0 1 1 0 1 1 0

theorem det_probe (w : CMat) (hw : ‖w‖ = 1) : ‖A.det‖ ≤ 6 * ‖A‖^2 * ‖A * w‖ := by
  calc
    ‖A.det‖ = ‖A.adjugate * (A*w)‖ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, norm_smul, hw, mul_one]
    _ ≤ ‖A.adjugate‖ * ‖A*w‖ := frobenius_norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (adj_norm A) (norm_nonneg _)

end Milton.P4
