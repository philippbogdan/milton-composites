import Milton.Common.Rotation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A pair of inverse matrices changes physical coordinates. Strains and
stresses act by contragredient congruences so their Frobenius pairing is
preserved for arbitrary invertible changes, including reflections. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds
open scoped InnerProductSpace Matrix
variable {d : ℕ} {A B : Mat d}

def pullCLM (A : Mat d) : Tensor d :=
  LinearMap.toContinuousLinearMap {
    toFun := pullback A
    map_add' := by
      intro F G
      apply mat_injective
      simp [mat_pullback,Matrix.add_mul,Matrix.mul_add]
    map_smul' := by
      intro a F
      apply mat_injective
      simp [mat_pullback]
  }

@[simp] theorem pullCLM_apply (A : Mat d) (F : V d) : pullCLM A F = pullback A F := rfl

def pullEquiv (hab : A*B = 1) : V d ≃L[ℝ] V d :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (pullCLM A).toLinearMap
    invFun := pullback B
    left_inv := by
      intro F
      change pullback B (pullback A F) = F
      rw [← pullback_mul,hab,pullback_one]
    right_inv := by
      intro F
      change pullback A (pullback B F) = F
      rw [← pullback_mul,mul_eq_one_comm.mp hab,pullback_one]
  }

@[simp] theorem pullEquiv_apply (hab : A*B = 1) (F : V d) :
    pullEquiv hab F = pullback A F := rfl

@[simp] theorem pullEquiv_symm (hab : A*B = 1) (F : V d) :
    (pullEquiv hab).symm F = pullback B F := rfl

theorem transpose_inverse (hab : A*B = 1) : Bᵀ * Aᵀ = 1 := by
  rw [← Matrix.transpose_mul, hab, Matrix.transpose_one]

def stressEquiv (hab : A*B = 1) : V d ≃L[ℝ] V d :=
  pullEquiv (transpose_inverse hab)

@[simp] theorem stressEquiv_apply (hab : A*B = 1) (H : V d) :
    stressEquiv hab H = pullback Bᵀ H := rfl

@[simp] theorem stressEquiv_symm (hab : A*B = 1) (H : V d) :
    (stressEquiv hab).symm H = pullback Aᵀ H := rfl

theorem inner_transpose (A : Mat d) (E S : V d) :
    ⟪pullback A E,S⟫_ℝ = ⟪E,pullback Aᵀ S⟫_ℝ := by
  rw [inner_mat,inner_mat,mat_pullback,mat_pullback,Matrix.transpose_transpose]
  have h : Aᵀ * mat E * A * mat S = Aᵀ * (mat E * (A * mat S)) := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm Aᵀ, Matrix.mul_assoc]

theorem inner_pair (hab : A*B = 1) (E S : V d) :
    ⟪pullback A E,pullback Bᵀ S⟫_ℝ = ⟪E,S⟫_ℝ := by
  rw [inner_transpose, ← pullback_mul,transpose_inverse hab,pullback_one]

theorem pull_norm (A : Mat d) (F : V d) :
    ‖pullback A F‖ ≤ ‖pullCLM A‖ * ‖F‖ := (pullCLM A).le_opNorm F

theorem pull_add (A : Mat d) (F G : V d) :
    pullback A (F+G) = pullback A F + pullback A G := map_add (pullCLM A) F G

theorem pull_sub (A : Mat d) (F G : V d) :
    pullback A (F-G) = pullback A F - pullback A G := map_sub (pullCLM A) F G

theorem pull_zero (A : Mat d) : pullback A 0 = 0 := map_zero (pullCLM A)

/-- The physical map x ↦ Ax as a lattice basis change. -/
def physical (hab : A*B = 1) : Lattice d :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := A.mulVecLin
    invFun := B.mulVec
    left_inv := by
      intro x
      change B *ᵥ A *ᵥ x = x
      rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hab,Matrix.one_mulVec]
    right_inv := by
      intro x
      change A *ᵥ B *ᵥ x = x
      rw [Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]
  }

theorem physical_apply (hab : A*B = 1) (x : X d) : physical hab x = A *ᵥ x := rfl

theorem physical_symm (hab : A*B = 1) (x : X d) : (physical hab).symm x = B *ᵥ x := rfl

theorem physical_flip (hab : A*B = 1) : physical (mul_eq_one_comm.mp hab) = (physical hab).symm :=
  ContinuousLinearEquiv.ext <| funext fun _ => rfl

theorem physical_basis (hab : A*B = 1) (i j : Fin d) :
    physical hab (Pi.single j 1) i = A i j := by
  rw [physical_apply]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

end Milton.P9
