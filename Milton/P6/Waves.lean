import Milton.Defs.P6Cell
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Ring

/-!
Fourier tests for a jump between two homogeneous states.  Work on the
unit torus, with complex scalars and an integral layer normal.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter UnitAddTorus
open scoped Topology Classical InnerProductSpace ENNReal

scoped instance completeG : CompleteSpace G := by
  unfold G
  infer_instance

/-- Embed a scalar field along one axis. -/
def axis (i : Fin 3) : H →ₗᵢ[ℂ] W where
  toFun f := PiLp.single 2 i f
  map_add' := by
    intro f g
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]
  map_smul' := by
    intro c f
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]
  norm_map' f := PiLp.norm_single 2 (fun _ : Fin 3 => H) i f

@[simp] theorem axis_apply (i j : Fin 3) (f : H) :
    axis i f j = if j = i then f else 0 :=
  PiLp.single_apply 2 H i f j

theorem inner_axis (v : W) (i : Fin 3) (f : H) :
    ⟪v, axis i f⟫_ℂ = ⟪v i, f⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem sum_axis (v : W) : ∑ i, axis i (v i) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 3 => H) j) (∑ i, axis i (v i)) = v j
  rw [map_sum]
  simp [PiLp.proj_apply]

theorem mode_norm (k : Fin 3 → ℤ) : ‖mode k‖ = 1 := orthonormal_mFourier.1 k

theorem mode_inner {k l : Fin 3 → ℤ} (h : k ≠ l) :
    ⟪mode k, mode l⟫_ℂ = 0 := orthonormal_mFourier.2 h

theorem mode_zero : mode 0 = Lp.const 2 (volume : Measure T) (1 : ℂ) := by
  apply Lp.ext
  refine (coeFn_mFourierLp 2 (0 : Fin 3 → ℤ)).trans ?_
  rw [mFourier_zero]
  exact (Lp.coeFn_const 2 (volume : Measure T) (1 : ℂ)).symm

theorem mean_inner (v : W) (i : Fin 3) : mean v i = ⟪axis i (mode 0), v⟫_ℂ := by
  rw [← inner_conj_symm, inner_axis, inner_conj_symm, mode_zero, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (volume : Measure T) (1 : ℂ)] with x hx
  simp [RCLike.inner_apply]

def polar (d : Fin 3 → ℤ) : H →L[ℂ] W :=
  ∑ i, (d i : ℂ) • (axis i).toContinuousLinearMap

@[simp] theorem polar_apply (d : Fin 3 → ℤ) (u : H) (i : Fin 3) :
    polar d u i = (d i : ℂ) • u := by
  change (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 3 => H) i) (polar d u) = _
  rw [polar, sum_apply, map_sum]
  simp [PiLp.proj_apply, apply_ite]

/-- A tangential vector, with opposite off-diagonal coefficients. -/
def skew (i j : Fin 3) (d : Fin 3 → ℤ) : H →L[ℂ] W :=
  (d i : ℂ) • (axis j).toContinuousLinearMap - (d j : ℂ) • (axis i).toContinuousLinearMap

theorem skew_apply (i j : Fin 3) (d : Fin 3 → ℤ) (u : H) :
    skew i j d u = (d i : ℂ) • axis j u - (d j : ℂ) • axis i u := rfl

private def gradMode (k : Fin 3 → ℤ) : W :=
  WithLp.toLp 2 fun i => (k i : ℂ) • mode k

theorem polar_mode_mem (k : Fin 3 → ℤ) : polar k (mode k) ∈ G := by
  have he : polar k (mode k) = gradMode k := by
    apply PiLp.ext
    exact fun i => polar_apply k (mode k) i
  rw [he]
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self k))

private theorem in_orth {v : W} (h : ∀ k, ⟪gradMode k, v⟫_ℂ = 0) : v ∈ Gᗮ := by
  unfold G
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,rfl⟩ := hu
    exact h k
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul a u _ hu => rw [inner_smul_left, hu, mul_zero]

theorem axis_mode_zero_mem (i : Fin 3) : axis i (mode 0) ∈ Gᗮ := by
  apply in_orth
  intro k
  rw [inner_axis]
  change ⟪(k i : ℂ) • mode k, mode 0⟫_ℂ = 0
  by_cases h : k = 0
  · simp [h]
  · rw [inner_smul_left, mode_inner h, mul_zero]

theorem load_mem (e : Fin 3 → ℂ) : load e ∈ Gᗮ := by
  rw [← sum_axis (load e)]
  apply Submodule.sum_mem
  intro i _
  have h : load e i = e i • mode 0 := by
    rw [mode_zero]
    change Lp.constL 2 (volume : Measure T) ℂ (e i) = e i • Lp.constL 2 (volume : Measure T) ℂ 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact Gᗮ.smul_mem _ (axis_mode_zero_mem _)

theorem skew_mode_mem (i j : Fin 3) (k : Fin 3 → ℤ) : skew i j k (mode k) ∈ Gᗮ := by
  apply in_orth
  intro l
  rw [skew_apply, inner_sub_right, inner_smul_right, inner_smul_right, inner_axis, inner_axis]
  change (k i : ℂ) * ⟪(l j : ℂ) • mode l, mode k⟫_ℂ -
    (k j : ℂ) * ⟪(l i : ℂ) • mode l, mode k⟫_ℂ = 0
  rw [inner_smul_left, inner_smul_left]
  by_cases h : l = k
  · subst l
    simp only [map_intCast]
    ring
  · rw [mode_inner h]
    simp

end Milton.P6
