import Milton.Common.Rotation
import Mathlib.Analysis.Matrix.Spectrum

/-!
A symmetric load can be diagonalized by a proper rotation. Every
permutation of the resulting diagonal entries can also be realized
by a proper rotation, using a sign change if necessary.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic
open scoped InnerProductSpace Matrix

variable {d : ℕ}

def diagV (x : X d) : V d :=
  ⟨WithLp.toLp 2 fun ij => if ij.1 = ij.2 then x ij.1 else 0, by
    intro i j
    change (if i = j then x i else 0) = (if j = i then x j else 0)
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]⟩

@[simp] theorem mat_diagV (x : X d) : mat (diagV x) = Matrix.diagonal x := rfl

@[simp] theorem trace_diagV (x : X d) : trace (diagV x) = ∑ i, x i := by
  rw [← mat_trace, mat_diagV, Matrix.trace_diagonal]

@[simp] theorem inner_diagV (x y : X d) :
    ⟪diagV x, diagV y⟫_ℝ = ∑ i, x i * y i := by
  rw [inner_mat, mat_diagV, mat_diagV, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

theorem diagV_eq_hydro (hd : 0 < d) {x : X d} (hx : ∀ i j, x i = x j) :
    ∃ a : ℝ, diagV x = a • hydro d := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨x i * Real.sqrt d, mat_injective ?_⟩
  rw [mat_diagV, mat_smul, mat_hydro, smul_smul,
    mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne']
  ext j k
  by_cases h : j = k
  · subst k; simp [hx j i]
  · simp [h]

private theorem correct_det (hd : 0 < d) {U : Mat d} (hU : Uᵀ * U = 1) :
    ∃ R : Mat d, rotation R ∧ ∀ (F : V d) (x : X d),
      Uᵀ * mat F * U = Matrix.diagonal x → pullback R F = diagV x := by
  let j : Fin d := ⟨0,hd⟩
  let s := fun i : Fin d => if i = j then U.det else (1:ℝ)
  let D : Mat d := Matrix.diagonal s
  have hu : U.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det hU
  have hs (i : Fin d) : s i * s i = 1 := by
    by_cases h : i = j <;> simp [s,h,hu]
  have hdiag (x : X d) : Dᵀ * Matrix.diagonal x * D = Matrix.diagonal x := by
    have hdt : Dᵀ = D := by simp [D]
    rw [hdt]
    unfold D
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_right_comm, hs, one_mul]
  have hD : Dᵀ * D = 1 := by
    simpa [Matrix.diagonal_one] using hdiag (fun _ => 1)
  refine ⟨U * D, ⟨?_,?_⟩, ?_⟩
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Dᵀ,
      hU, Matrix.mul_one, hD]
  · rw [Matrix.det_mul]
    have he : D.det = U.det := by
      rw [show D = _ from rfl, Matrix.det_diagonal]
      simp [s]
    rw [he, hu]
  · intro F x hx
    apply mat_injective
    rw [mat_pullback, mat_diagV, Matrix.transpose_mul]
    calc
      _ = Dᵀ * (Uᵀ * mat F * U) * D := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hx, hdiag]

/-- The spectral theorem with a proper eigenframe. -/
theorem rotation_diagonal (hd : 0 < d) (F : V d) :
    ∃ R : Mat d, rotation R ∧ ∃ x : X d, pullback R F = diagV x := by
  have hF : (mat F).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (transpose_mat F)
  let U : Mat d := hF.eigenvectorUnitary.val
  have hu : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hF.eigenvectorUnitary.property
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  obtain ⟨R,hR,hr⟩ := correct_det hd hu
  refine ⟨R,hR,RCLike.ofReal ∘ hF.eigenvalues,hr _ _ ?_⟩
  have he : mat F = U * Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) * Uᵀ := by
    have h := hF.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  conv_lhs => rw [he]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Permuting principal axes need never reverse orientation. -/
theorem rotation_perm (hd : 0 < d) (π : Equiv.Perm (Fin d)) :
    ∃ R : Mat d, rotation R ∧ ∀ x : X d, pullback R (diagV x) = diagV (x ∘ π) := by
  let U : Mat d := Matrix.of fun i j => if i = π j then 1 else 0
  have hu : Uᵀ * U = 1 := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]
  obtain ⟨R,hR,hr⟩ := correct_det hd hu
  refine ⟨R,hR,fun x => hr _ _ ?_⟩
  rw [mat_diagV]
  ext i j
  rw [Matrix.mul_apply]
  simp [U, Matrix.mul_diagonal, Matrix.diagonal_apply, ite_mul, mul_ite, eq_comm]
  by_cases h : i = j <;> simp [h]

end Milton.Bounds
