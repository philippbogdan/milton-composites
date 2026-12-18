import Milton.Defs.Bounds
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-!
Conjugating stresses and strains by an arbitrary proper rotation preserves
the Frobenius product and the hydrostatic load. We use the same change of
coordinates for stiffness and compliance.
-/
noncomputable section
namespace Milton.Bounds

open Milton.Elastic
open scoped InnerProductSpace Matrix

variable {d : ℕ}

/-- A symmetric strain expressed as a square matrix. -/
def mat (F : V d) : Mat d := Matrix.of fun i j => F.val (i,j)

theorem mat_apply (F : V d) (i j : Fin d) : mat F i j = F.val (i,j) := rfl

theorem mat_symm (F : V d) (i j : Fin d) : mat F i j = mat F j i := F.property i j

@[simp] theorem transpose_mat (F : V d) : (mat F)ᵀ = mat F :=
  Matrix.ext fun i j => mat_symm F j i

theorem mat_injective : Function.Injective (mat (d := d)) := by
  intro x y h
  exact Subtype.ext (PiLp.ext fun ij => congrArg (fun M => M ij.1 ij.2) h)

@[simp] theorem mat_zero : mat (0 : V d) = 0 := rfl
@[simp] theorem mat_add (F G : V d) : mat (F + G) = mat F + mat G := rfl
@[simp] theorem mat_sub (F G : V d) : mat (F - G) = mat F - mat G := rfl
@[simp] theorem mat_smul (r : ℝ) (F : V d) : mat (r • F) = r • mat F := rfl

theorem mat_trace (F : V d) : (mat F).trace = trace F := rfl

theorem inner_mat (F G : V d) : ⟪F, G⟫_ℝ = (mat F * mat G).trace := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mat_symm G j i]
  simp [mat, mul_comm]

theorem mat_pullback (R : Mat d) (F : V d) :
    mat (pullback R F) = Rᵀ * mat F * R := by
  have hh : ∀ i j, (∑ k, ∑ l, R k i * F.val (k,l) * R l j) =
      (Rᵀ * mat F * R) i j := by
    intro i j
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, mat, Finset.mul_sum, mul_assoc]
  have ht : (Rᵀ * mat F * R)ᵀ = Rᵀ * mat F * R := by simp [Matrix.mul_assoc]
  refine Matrix.ext fun i j => ?_
  change ((∑ k, ∑ l, R k i * F.val (k,l) * R l j) +
      (∑ k, ∑ l, R k j * F.val (k,l) * R l i)) / 2 = _
  rw [hh i j, hh j i]
  have hh' : (Rᵀ * mat F * R) j i = (Rᵀ * mat F * R) i j :=
    congrArg (fun M : Mat d => M i j) ht
  rw [hh']
  exact add_self_div_two _

@[simp] theorem pullback_one (F : V d) : pullback 1 F = F := by
  apply mat_injective
  simp [mat_pullback]

theorem pullback_mul (R U : Mat d) (F : V d) :
    pullback (R * U) F = pullback U (pullback R F) := by
  apply mat_injective
  simp [mat_pullback, Matrix.mul_assoc]

variable {R U : Mat d}

theorem rotation.mul (hR : rotation R) (hU : rotation U) : rotation (R * U) := by
  constructor
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ,
      hR.1, Matrix.mul_one, hU.1]
  · rw [Matrix.det_mul, hR.2, hU.2, one_mul]

theorem rotation.transpose (hR : rotation R) : rotation Rᵀ :=
  ⟨by rw [Matrix.transpose_transpose, mul_eq_one_comm]; exact hR.1,
    by rw [Matrix.det_transpose, hR.2]⟩

theorem rotation.self_mul_transpose (hR : rotation R) : R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR.1

theorem rotation.trace_pullback (hR : rotation R) (F : V d) :
    trace (pullback R F) = trace F := by
  rw [← mat_trace, mat_pullback, Matrix.trace_mul_cycle, hR.self_mul_transpose,
    Matrix.one_mul, mat_trace]

theorem rotation.inner_pullback (hR : rotation R) (F G : V d) :
    ⟪pullback R F, pullback R G⟫_ℝ = ⟪F, G⟫_ℝ := by
  rw [inner_mat, inner_mat, mat_pullback, mat_pullback]
  have idm (M N : Mat d) : Rᵀ * M * R * (Rᵀ * N * R) = Rᵀ * (M * N) * R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Rᵀ * M),
       hR.self_mul_transpose, Matrix.mul_one, Matrix.mul_assoc Rᵀ]
  rw [idm, Matrix.trace_mul_cycle, hR.self_mul_transpose, Matrix.one_mul]

theorem mat_hydro (d : ℕ) :
    mat (hydro d) = (Real.sqrt d)⁻¹ • (1 : Mat d) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [mat, hydro, sym, add_self_div_two]
  · simp [mat, hydro, sym, h, Ne.symm h]

theorem rotation.hydro_pullback (hR : rotation R) : pullback R (hydro d) = hydro d := by
  apply mat_injective
  rw [mat_pullback, mat_hydro, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hR.1]

/-- Action on symmetric tensors of order two. -/
def pull (R : Mat d) (hR : rotation R) : V d ≃ₗᵢ[ℝ] V d where
  toFun := pullback R
  invFun := pullback Rᵀ
  left_inv F := by rw [← pullback_mul, hR.self_mul_transpose, pullback_one]
  right_inv F := by rw [← pullback_mul, hR.1, pullback_one]
  map_add' F G := by
    apply mat_injective
    simp [mat_pullback, Matrix.add_mul, Matrix.mul_add]
  map_smul' r F := by
    apply mat_injective
    simp [mat_pullback]
  norm_map' F := by
    change ‖pullback R F‖ = _
    have hh := hR.inner_pullback F F
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (pullback R F), norm_nonneg F]

@[simp] theorem pull_apply (hR : rotation R) (F : V d) :
    pull R hR F = pullback R F := rfl

@[simp] theorem pull_symm_apply (hR : rotation R) (F : V d) :
    (pull R hR).symm F = pullback Rᵀ F := rfl

theorem rotation.norm_pullback (hR : rotation R) (F : V d) : ‖pullback R F‖ = ‖F‖ :=
  (pull R hR).norm_map F

/-- Stiffness or compliance of a rotated body. -/
def turn (R : Mat d) (hR : rotation R) (C : Tensor d) : Tensor d :=
  ((pull R hR).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (C.comp ((pull R hR).toContinuousLinearEquiv.toContinuousLinearMap))

theorem turn_apply (hR : rotation R) (C : Tensor d) (F : V d) :
    turn R hR C F = pullback Rᵀ (C (pullback R F)) := rfl

theorem turn_inner (hR : rotation R) (C : Tensor d) (F G : V d) :
    ⟪F, turn R hR C G⟫_ℝ = ⟪pullback R F, C (pullback R G)⟫_ℝ := by
  rw [← hR.inner_pullback F, turn_apply, ← pullback_mul, hR.1, pullback_one]

theorem quad_turn (hR : rotation R) (C : Tensor d) (F : V d) :
    quad (turn R hR C) F = quad C (pullback R F) := turn_inner hR C F F

theorem pd_turn (hR : rotation R) {C : Tensor d} (hC : pd C) : pd (turn R hR C) := by
  constructor
  · intro F G
    rw [real_inner_comm G (turn R hR C F), turn_inner, turn_inner,
      hC.1, real_inner_comm]
  · intro F hF
    rw [quad_turn]
    exact hC.2 _ ((map_ne_zero_iff (pull R hR) (pull R hR).injective).2 hF)

theorem inverses_turn (hR : rotation R) {C S : Tensor d} (hp : inverses C S) :
    inverses (turn R hR C) (turn R hR S) := by
  refine ⟨pd_turn hR hp.1, pd_turn hR hp.2.1, fun F => ?_⟩
  simp only [turn_apply, ← pullback_mul, hR.1, pullback_one, (hp.2.2 _).1, (hp.2.2 _).2,
    hR.self_mul_transpose, and_self]

end Milton.Bounds
