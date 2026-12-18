import Milton.P4.Variance
import Mathlib.Analysis.Matrix.Spectrum

/-!
The spectral data for the real symmetric geometric field, acting on
a complex probe. In particular a bound on the largest eigenvalue
bounds the whole matrix since its trace is prescribed.
-/
noncomputable section
namespace Milton.P4

open Matrix Label
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {b : ℝ}

theorem norm_unitary_left {U : CMat} (h : Uᴴ * U = 1) (X : CMat) :
    ‖U * X‖ = ‖X‖ := by
  have he : ip (U * X) (U * X) = ip X X := by
    rw [ip, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, one_mul, ip]
  have hq : ‖U * X‖^2 = ‖X‖^2 := by rw [← ip_self_re, he, ip_self_re]
  nlinarith [norm_nonneg (U*X), norm_nonneg X]

theorem norm_unitary_right {U : CMat} (h : U * Uᴴ = 1) (X : CMat) :
    ‖X * U‖ = ‖X‖ := by
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul, norm_unitary_left (by
    rw [conjTranspose_conjTranspose]; exact h), frobenius_norm_conjTranspose]

theorem diagonal_ip (v : Vec) (w : CMat) :
    ip w (diagonal (fun j => (v j:ℂ)) * w) =
      ↑(∑ i, ∑ j, v i * ‖w i j‖^2) := by
  rw [Finset.sum_comm]
  simp only [ip, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_apply, Matrix.diagonal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

namespace Label
variable (i : Label b)

theorem hermitianW : (cpx i.W).IsHermitian := by
  show (cpx i.W)ᴴ = cpx i.W
  rw [cpx_adj, i.symm]

def eig : Vec := i.hermitianW.eigenvalues
def basisW : CMat := i.hermitianW.eigenvectorUnitary.val
def diagW : CMat := Matrix.diagonal fun j => (i.eig j : ℂ)

theorem basisW_adj : i.basisW * i.basisWᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp i.hermitianW.eigenvectorUnitary.property

theorem adj_basisW : i.basisWᴴ * i.basisW = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp i.hermitianW.eigenvectorUnitary.property

theorem W_decomp : cpx i.W = i.basisW * i.diagW * i.basisWᴴ := by
  have e := i.hermitianW.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at e
  exact e

theorem eig_sum : i.W.trace = ∑ j, i.eig j := by
  have he : (i.W.trace:ℂ) = ∑ j, (i.eig j:ℂ) := by
    rw [show (i.W.trace:ℂ) = (cpx i.W).trace by simp [Matrix.trace]]
    exact i.hermitianW.trace_eq_sum_eigenvalues
  exact_mod_cast he

theorem max_eigen : ∃ k, ∀ j, i.eig j ≤ i.eig k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ i.eig Finset.univ_nonempty
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

def high : ℝ := max 0 (i.eig i.max_eigen.choose)

theorem high_nonneg : 0 ≤ i.high := le_max_left _ _

theorem eig_le (j) : i.eig j ≤ i.high :=
  (i.max_eigen.choose_spec j).trans (le_max_right _ _)

theorem eig_high (hp : 0 < i.high) : ∃ k, i.eig k = i.high := by
  refine ⟨i.max_eigen.choose, ?_⟩
  unfold high at *
  exact (max_eq_right (lt_of_not_ge (fun h => hp.not_ge (max_le le_rfl h))).le).symm

theorem W_bound (hb : 0 < b) : ‖i.W‖ ≤ 6 * (1 + i.high) := by
  have he : -1 ≤ i.eig 0 + i.eig 1 + i.eig 2 := by
    have h := i.eig_sum
    rw [tr_eq, Fin.sum_univ_three] at h
    linarith [i.χ_nonneg]
  have hm : 0 ≤ i.high := i.high_nonneg
  have hj (j) : |i.eig j| ≤ 2*(1+i.high) := by
    rw [abs_le]
    refine ⟨?_, by linarith [i.eig_le j]⟩
    fin_cases j
    · change _ ≤ i.eig 0
      linarith [i.eig_le 1, i.eig_le 2]
    · change _ ≤ i.eig 1
      linarith [i.eig_le 0, i.eig_le 2]
    · change _ ≤ i.eig 2
      linarith [i.eig_le 0, i.eig_le 1]
  rw [← norm_cpx, W_decomp, norm_unitary_right (by rw [conjTranspose_conjTranspose, i.adj_basisW]),
    norm_unitary_left i.adj_basisW, show 6 * (1 + i.high) = 3 * (2*(1+i.high)) by ring]
  apply cnorm_of_entries _ (by positivity)
  intro j k
  by_cases hjk : j = k
  · simpa [diagW, hjk, Complex.norm_real] using hj k
  simp [diagW, hjk]
  positivity

theorem W_rayleigh (w : CMat) (hw : ‖w‖ = 1) :
    ∃ μ : ℝ, μ ≤ i.high ∧ ip w (act i.W w) = (μ:ℂ) := by
  let a := i.basisWᴴ * w
  have ha : ‖a‖ = 1 := (norm_unitary_left
    (by rw [conjTranspose_conjTranspose, i.basisW_adj]) w).trans hw
  refine ⟨∑ j, ∑ k, i.eig j * ‖a j k‖^2, ?_, ?_⟩
  · calc
      _ ≤ ∑ j, ∑ k, i.high * ‖a j k‖^2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (i.eig_le j) (sq_nonneg _)
      _ = i.high := by simp only [← Finset.mul_sum, ← mnorm_sq, ha, one_pow, mul_one]
  · rw [← diagonal_ip]
    unfold a act
    rw [W_decomp]
    simp only [ip, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, diagW]

end Label
end Milton.P4
