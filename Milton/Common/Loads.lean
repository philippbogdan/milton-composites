import Milton.Common.Rotation
import Milton.Common.Isotropic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
An orthonormal load basis has one hydrostatic direction and exactly q
traceless directions. This construction counts the independent entries
of a symmetric matrix before taking the orthogonal complement.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Module Submodule
open scoped InnerProductSpace

variable {d : ℕ}

theorem hydro_eq_eye (d : ℕ) : hydro d = (Real.sqrt d)⁻¹ • eye d := by
  apply mat_injective
  rw [mat_hydro, mat_smul]
  rfl

theorem hydro_inner (F : V d) :
    ⟪hydro d, F⟫_ℝ = (Real.sqrt d)⁻¹ * trace F := by
  rw [hydro_eq_eye, tensor_inner_smul_left, eye_inner]

theorem hydro_unit (hd : 0 < d) : ⟪hydro d, hydro d⟫_ℝ = 1 := by
  rw [hydro_eq_eye, tensor_inner_smul_left, tensor_inner_smul_right, eye_inner,
    trace_eye, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]

theorem hydro_ne (hd : 0 < d) : hydro d ≠ 0 :=
  real_inner_self_pos.mp ((hydro_unit hd).symm ▸ zero_lt_one)

theorem q_pos (hd : d = 2 ∨ d = 3) : 0 < q d := by
  rcases hd with rfl | rfl <;> decide

/-- Indexing the entries on and above the diagonal. -/
private abbrev Upper (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

private def fillUpper (f : Upper d → ℝ) : V d :=
  ⟨WithLp.toLp 2 fun ij => f ⟨(min ij.1 ij.2, max ij.1 ij.2), min_le_max⟩, by
    intro i j
    change f ⟨(min i j, max i j), _⟩ = f ⟨(min j i, max j i), _⟩
    congr 1
    apply Subtype.ext
    exact Prod.ext (min_comm _ _) (max_comm _ _)⟩

private def upperEquiv (d : ℕ) : V d ≃ₗ[ℝ] (Upper d → ℝ) where
  toFun F ij := F.val ij.val
  invFun := fillUpper
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := by
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨i,j⟩
    change F.val (min i j, max i j) = F.val (i,j)
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji]
      exact F.property j i
  right_inv f := by
    funext ij
    change f ⟨(min ij.val.1 ij.val.2, max ij.val.1 ij.val.2), _⟩ = f ij
    congr 1
    apply Subtype.ext
    exact Prod.ext (min_eq_left ij.property) (max_eq_right ij.property)

theorem finrank_V (hd : d = 2 ∨ d = 3) : finrank ℝ (V d) = 1 + q d := by
  rw [(upperEquiv d).finrank_eq, finrank_pi]
  rcases hd with rfl | rfl <;> decide

theorem hydro_orthogonal_iff (hd : 0 < d) (F : V d) :
    F ∈ (ℝ ∙ hydro d)ᗮ ↔ trace F = 0 := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.mpr hd)
  rw [mem_orthogonal_singleton_iff_inner_right, hydro_inner,
    mul_eq_zero, or_iff_right (inv_ne_zero hs.ne')]

theorem loads_nonempty (hd : d = 2 ∨ d = 3) : Nonempty (Loads d) := by
  have hd' : 0 < d := by omega
  let D := (ℝ ∙ hydro d)ᗮ
  have hr : finrank ℝ D = q d := by
    have he := (ℝ ∙ hydro d).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (hydro_ne hd'), finrank_V hd] at he
    exact Nat.add_left_cancel he
  let B := (stdOrthonormalBasis ℝ D).reindex (finCongr hr)
  have ht (i) : trace (B i).val = 0 := (hydro_orthogonal_iff hd' _).mp (B i).property
  refine ⟨⟨fun i => (B i).val, ht, ?_, ?_⟩⟩
  · intro i j
    exact orthonormal_iff_ite.mp B.orthonormal i j
  · intro F
    let a := ⟪hydro d, F⟫_ℝ
    let G : D := ⟨F - a • hydro d, by
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, tensor_inner_smul_right,
        hydro_unit hd', mul_one]
      exact sub_self _⟩
    have hG (i : Fin (q d)) : B.repr G i = ⟪(B i).val, F⟫_ℝ := by
      rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
      change ⟪(B i).val, F - a • hydro d⟫_ℝ = _
      rw [inner_sub_right, tensor_inner_smul_right, real_inner_comm (hydro d),
        hydro_inner, ht i, mul_zero, mul_zero, sub_zero]
    have he := congrArg (fun X : D => X.val) (B.sum_repr G)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hG] at he
    rw [he]
    exact (add_sub_cancel _ _).symm

theorem Loads.dev_unit (B : Loads d) (i : Fin (q d)) : ⟪B.dev i,B.dev i⟫_ℝ = 1 := by
  simpa only [↓reduceIte] using B.ortho i i

theorem Loads.dev_ne (B : Loads d) (i : Fin (q d)) : B.dev i ≠ 0 :=
  real_inner_self_pos.mp (by rw [B.dev_unit]; exact zero_lt_one)

end Milton.Bounds
