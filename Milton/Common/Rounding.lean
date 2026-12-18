import Milton.Defs.Bounds
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A common integer covering for all trial modes. Entrywise floor rounding
preserves the reciprocal basis in the limit after rescaling. Nonsingularity
is only needed eventually.
-/
noncomputable section
namespace Milton.Bounds
open Milton.Elastic Filter
open scoped Topology Matrix

variable {d : ℕ}

private theorem floor_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (⌊(n:ℝ)*x⌋ : ℝ)) atTop (𝓝 x) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => x - (n:ℝ)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    rw [le_inv_mul_iff₀ hn', mul_sub, mul_inv_cancel₀ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n:ℝ)*x)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    exact (inv_mul_le_iff₀ hn').mpr (Int.floor_le _)

/-- The matrices are independent of k. Their real images are invertible
for all sufficiently large n. No orientation restriction is needed. -/
theorem rounded_matrices (K : Lattice d) :
    ∃ R : ℕ → Matrix (Fin d) (Fin d) ℤ,
      (∀ᶠ n in atTop, IsUnit ((R n).map (fun a : ℤ => (a : ℝ)))) ∧
      ∀ k : Frequency d,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • frequency (cube d) ((R n) *ᵥ k)) atTop
          (𝓝 (frequency K k)) := by
  let A := LinearMap.toMatrix' K.toLinearMap
  let R : ℕ → Matrix (Fin d) (Fin d) ℤ :=
    fun n => Matrix.of fun i j => ⌊(n:ℝ) * A i j⌋
  let B : ℕ → Mat d := fun n => (n : ℝ)⁻¹ • (R n).map (fun a : ℤ => (a : ℝ))
  have hl : Tendsto B atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact floor_limit (A i j)
  refine ⟨R, ?_, fun k => ?_⟩
  · have ha : A.det ≠ 0 := by
      rw [show A = LinearMap.toMatrix' K.toLinearMap from rfl,
        LinearMap.det_toMatrix', ← isUnit_iff_ne_zero]
      have hu : IsUnit K.toLinearMap :=
        (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr K.injective)
      exact hu.map LinearMap.det
    have hc : Continuous (fun C : Mat d => C.det) := continuous_id.matrix_det
    have hd : Tendsto (fun n => (B n).det) atTop (𝓝 A.det) :=
      (hc.tendsto A).comp hl
    filter_upwards [hd.eventually_ne ha] with n hn
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    apply hn
    unfold B
    rw [Matrix.det_smul, hz, mul_zero]
  · let v : X d := fun i => (k i : ℝ)
    have hc : Continuous (fun C : Mat d => C *ᵥ v) := by
      apply continuous_pi
      intro i
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ => ?_
      fun_prop
    have hm : Tendsto (fun n => B n *ᵥ v) atTop (𝓝 (A *ᵥ v)) :=
      (hc.tendsto A).comp hl
    have he : A *ᵥ v = frequency K k := LinearMap.toMatrix'_mulVec _ _
    rw [he] at hm
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    unfold B
    rw [Matrix.smul_mulVec]
    congr 1
    ext i
    change _ = (((R n) *ᵥ k) i : ℝ)
    simp [Matrix.mulVec, dotProduct, v]

end Milton.Bounds
