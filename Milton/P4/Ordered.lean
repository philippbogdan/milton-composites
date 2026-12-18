import Milton.P4.SpectralBasic
import Milton.P4.Eigen
import Mathlib.Tactic.FinCases

/-!
An ordered orthonormal eigenframe and its associated cofactor frame.
No simple spectrum, invertibility or positivity is assumed.
-/
noncomputable section
namespace Milton.P4.Patch

open Matrix
open scoped Matrix.Norms.Frobenius

variable {d : Fin 3 → Vec} {A : Mat}

theorem Frame.orthogonal (hd : Frame d) : Matrix.of d * (Matrix.of d)ᵀ = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact hd i j

theorem Frame.orthogonal' (hd : Frame d) : (Matrix.of d)ᵀ * Matrix.of d = 1 :=
  mul_eq_one_comm.mp hd.orthogonal

theorem spectral_repr (d : Fin 3 → Vec) (g : Vec) :
    spectral d g = (Matrix.of d)ᵀ * Matrix.diagonal g * Matrix.of d := by
  ext i j
  rw [spectral, Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  ring

theorem spectral_identity (hd : Frame d) : spectral d (fun _ => 1) = 1 := by
  rw [spectral_repr, Matrix.diagonal_one, Matrix.mul_one, hd.orthogonal']

theorem ordered (hA : A.IsSymm) :
    ∃ d : Fin 3 → Vec, Frame d ∧ ∃ g : Vec, Monotone g ∧ A = spectral d g := by
  obtain ⟨l,d,hd,hres⟩ := symmetric_spectral hA
  let σ := Tuple.sort l
  refine ⟨d ∘ σ, ?_, l ∘ σ, Tuple.monotone_sort l, ?_⟩
  · intro i j
    simp only [Function.comp_apply, hd, Equiv.apply_eq_iff_eq]
  · rw [hres, spectral]
    exact (Equiv.sum_comp σ (fun i => l i • vecMulVec (d i) (d i))).symm

private theorem Frame.det_sq (hd : Frame d) : (Matrix.of d).det * (Matrix.of d).det = 1 := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det hd.orthogonal

theorem det_spectral (hd : Frame d) (g : Vec) :
    (spectral d g).det = g 0 * g 1 * g 2 := by
  rw [spectral_repr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, mul_right_comm, hd.det_sq, one_mul, Fin.prod_univ_three]

private theorem orthogonal_adj (D : Mat) (h : D * Dᵀ = 1) :
    D.adjugate = D.det • Dᵀ := by
  calc
    _ = (D.adjugate * D) * Dᵀ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

private theorem adj_in_frame (hd : Frame d) (B : Mat) :
    ((Matrix.of d)ᵀ * B * Matrix.of d).adjugate =
    (Matrix.of d)ᵀ * B.adjugate * Matrix.of d := by
  have ht := orthogonal_adj (Matrix.of d)ᵀ (by rw [Matrix.transpose_transpose, hd.orthogonal'])
  rw [Matrix.det_transpose, Matrix.transpose_transpose] at ht
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    orthogonal_adj _ hd.orthogonal, ht, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, smul_smul, hd.det_sq, one_smul, Matrix.mul_assoc]

private theorem adj_diag (α : ℝ) (g : Vec) :
    α • (1:Mat) - (Matrix.diagonal g - 1).adjugate = Matrix.diagonal (stresses α g) := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stresses]

theorem stress_spectral (hd : Frame d) (α : ℝ) (g : Vec) :
    stress α (spectral d g) = spectral d (stresses α g) := by
  have hsub : spectral d g - 1 = (Matrix.of d)ᵀ * (Matrix.diagonal g - 1) * Matrix.of d := by
    rw [spectral_repr, mul_sub, Matrix.mul_one, sub_mul, hd.orthogonal']
  rw [stress, hsub, adj_in_frame hd, spectral_repr, ← adj_diag, mul_sub, Matrix.mul_smul,
    Matrix.mul_one, sub_mul, Matrix.smul_mul, hd.orthogonal']

theorem norm_spectral (hd : Frame d) (g : Vec) :
    ‖spectral d g‖^2 = ∑ i, g i^2 := by
  rw [← dot_self, dot, (spectral_isSymm d g).eq, spectral_mul hd, spectral_trace hd]
  simp only [Pi.mul_apply, sq]

end Milton.P4.Patch
