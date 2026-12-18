import Milton.P4.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
The spectral resolution used for the coating. In every direction with
strictly positive weight the other matrix must have tangential columns.
-/
noncomputable section
namespace Milton.P4
open Matrix

private theorem resolve {P : Mat} (h : P.IsHermitian) :
    ∃ d : Fin 3 → Vec, (∀ i j, d i ⬝ᵥ d j = if i=j then 1 else 0) ∧
      P = ∑ i, h.eigenvalues i • Matrix.vecMulVec (d i) (d i) ∧
      ∀ i, P *ᵥ d i = h.eigenvalues i • d i := by
  let Q : Mat := h.eigenvectorUnitary.val
  have ho : Qᵀ * Q = 1 := by
    have e := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at e
    exact e
  have hd : P = Q * Matrix.diagonal h.eigenvalues * Qᵀ := by
    have e := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at e
    exact e
  refine ⟨fun i j => Q j i, ?_, ?_, ?_⟩
  · intro i j
    rw [← Matrix.one_apply, ← ho]
    rfl
  · conv_lhs => rw [hd]
    ext j k
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_apply, Matrix.mul_diagonal]
    ring
  · intro i
    have e := h.mulVec_eigenvectorBasis i
    simpa only [Q, Matrix.IsHermitian.eigenvectorUnitary_apply] using e

/-- Real symmetric matrices are sums of weighted orthogonal projectors. -/
theorem symmetric_spectral {G : Mat} (hG : G.IsSymm) :
    ∃ l : Vec, ∃ d : Fin 3 → Vec, (∀ i j, d i ⬝ᵥ d j = if i=j then 1 else 0) ∧
      G = ∑ i, l i • Matrix.vecMulVec (d i) (d i) := by
  obtain ⟨d,ho,he,-⟩ := resolve (Matrix.isHermitian_iff_isSymm.mpr hG)
  exact ⟨_,d,ho,he⟩

/-- Only the positive eigenvalues contribute actual cuts. -/
theorem coating_spectral {P U : Mat} (hP : P.PosSemidef) (hPU : P * U = 0) :
    ∃ l : Vec, ∃ d : Fin 3 → Vec, (∀ i, 0 ≤ l i) ∧ (∀ i, d i ⬝ᵥ d i = 1) ∧
      (∀ i, l i ≠ 0 → d i ᵥ* U = 0) ∧
      P = ∑ i, l i • Matrix.vecMulVec (d i) (d i) := by
  obtain ⟨d,ho,he,hev⟩ := resolve hP.1
  refine ⟨_, d, hP.eigenvalues_nonneg, fun i => by simpa using ho i i, ?_, he⟩
  intro i hi
  have h : (hP.1.eigenvalues i) • (d i ᵥ* U) = 0 := by
    rw [← Matrix.smul_vecMul, ← hev, Matrix.vecMul_mulVec,
      (Matrix.isHermitian_iff_isSymm.mp hP.1).eq, hPU, Matrix.vecMul_zero]
  exact (smul_eq_zero.mp h).resolve_left hi

end Milton.P4
