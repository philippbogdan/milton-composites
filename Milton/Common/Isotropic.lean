import Milton.Defs.Elastic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The volumetric and shear readings for isotropic elasticity. -/
noncomputable section
namespace Milton.Elastic

open scoped InnerProductSpace

variable {d : ℕ} {κ μ : ℝ} {D : Tensor d}

/-- Identity matrix as an element of the symmetric strain space. -/
def eye (d : ℕ) : V d :=
  ⟨WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then (1 : ℝ) else 0), by
    intro i j
    change (if i = j then (1 : ℝ) else 0) = (if j = i then (1 : ℝ) else 0)
    simp only [eq_comm (a := i)]⟩

@[simp] theorem eye_apply (i j : Fin d) :
    (eye d).val (i,j) = if i = j then 1 else 0 := rfl

@[simp] theorem trace_eye (d : ℕ) : trace (eye d) = (d : ℝ) := by
  simp [trace]

theorem inner_eq_sum (F H : V d) :
    ⟪F,H⟫_ℝ = ∑ i, ∑ j, F.val (i,j) * H.val (i,j) := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [mul_comm]

@[simp] theorem eye_inner (F : V d) : ⟪eye d,F⟫_ℝ = trace F := by
  rw [inner_eq_sum]
  simp [trace, ite_mul]

@[simp] theorem inner_eye (F : V d) : ⟪F,eye d⟫_ℝ = trace F := by
  rw [real_inner_comm, eye_inner]

theorem trace_sq_le (F : V d) : trace F ^ 2 ≤ (d : ℝ) * ⟪F,F⟫_ℝ := by
  simpa only [eye_inner, trace_eye, sq] using real_inner_mul_inner_self_le (eye d) F

/-- Isotropic stiffness in the normalization where the shear eigenvalue is 2μ. -/
def iso (d : ℕ) (κ μ : ℝ) : Tensor d :=
  (2 * μ) • ContinuousLinearMap.id ℝ (V d) +
    (κ - 2 * μ / d) • InnerProductSpace.rankOne ℝ (eye d) (eye d)

theorem iso_apply (F : V d) (κ μ : ℝ) :
    iso d κ μ F = (2 * μ) • F + ((κ - 2 * μ / d) * trace F) • eye d := by
  simp only [iso, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, eye_inner, smul_smul]

theorem tensor_inner_smul_right (F H : V d) (r : ℝ) :
    ⟪F, r • H⟫_ℝ = r * ⟪F,H⟫_ℝ := real_inner_smul_right F H r

theorem tensor_inner_smul_left (F H : V d) (r : ℝ) :
    ⟪r • F, H⟫_ℝ = r * ⟪F,H⟫_ℝ := real_inner_smul_left F H r

theorem iso_isotropic (d : ℕ) (κ μ : ℝ) : isotropic (iso d κ μ) κ μ := by
  constructor
  · intro F H
    simp only [iso_apply, inner_add_right, inner_add_left, tensor_inner_smul_right,
      tensor_inner_smul_left, eye_inner, inner_eye]
    ring
  · intro F
    simp only [quad, iso_apply, inner_add_right, tensor_inner_smul_right, inner_eye]
    ring

theorem isotropic.pd (h : isotropic D κ μ) (hκ : 0 < κ) (hμ : 0 < μ) : pd D := by
  refine ⟨h.1, fun F hF => ?_⟩
  rw [h.2]
  have hi : 0 < ⟪F,F⟫_ℝ := real_inner_self_pos.mpr hF
  have hμ' : 0 < 2 * μ := by positivity
  by_cases ht : trace F = 0
  · simpa [ht] using mul_pos hμ' hi
  have htr : 0 < trace F ^ 2 := sq_pos_of_ne_zero ht
  have hd : (0 : ℝ) < d := pos_of_mul_pos_left (lt_of_lt_of_le htr (trace_sq_le F)) hi.le
  have ht' : 0 ≤ ⟪F,F⟫_ℝ - trace F ^ 2 / d :=
    sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by rw [mul_comm]; exact trace_sq_le F))
  have hpos := add_pos_of_nonneg_of_pos (mul_nonneg hμ'.le ht') (mul_pos hκ htr)
  convert hpos using 1
  ring

theorem iso_pd (d : ℕ) (hκ : 0 < κ) (hμ : 0 < μ) : pd (iso d κ μ) :=
  (iso_isotropic d κ μ).pd hκ hμ

theorem isotropic.quad_eye (h : isotropic D κ μ) :
    quad D (eye d) = κ * (d : ℝ) ^ 2 := by
  rw [h.2, eye_inner, trace_eye]
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  field_simp
  ring

theorem isotropic.quad_shear (h : isotropic D κ μ) {F : V d} (ht : trace F = 0) :
    quad D F = 2 * μ * ⟪F,F⟫_ℝ := by
  rw [h.2, ht]
  ring

/-- A nonzero pure shear exists in any dimension at least two. -/
theorem exists_shear (hd : 2 ≤ d) : ∃ F : V d, trace F = 0 ∧ F ≠ 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let F : V d := sym fun k l => if k = i ∧ l = j then 2 else 0
  have hf (k l : Fin d) : F.val (k,l) =
      ((if k = i ∧ l = j then 2 else 0) + (if l = i ∧ k = j then 2 else 0)) / (2:ℝ) := rfl
  refine ⟨F, Finset.sum_eq_zero fun k _ => ?_, ?_⟩
  · have hn : ¬(k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
    simp [hf, hn]
  · intro h
    have hne : F.val (i,j) ≠ 0 := by simp [hf, hij]
    exact hne (by rw [h]; rfl)

end Milton.Elastic
