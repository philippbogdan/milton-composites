import Milton.P5.CellTrial

/-!
Pass from continuous symbols to the singleton axes on a fixed periodic
cell. Parseval and dominated convergence apply to the square-summable
Fourier coefficients of its indicator, with no regularity on its boundary.
-/
noncomputable section
namespace Milton.P5
open MeasureTheory Filter Milton.Transport
open scoped Milton.Transport InnerProductSpace Topology Classical

/-- The nonzero frequencies perpendicular to coordinate i. -/
def perpendicular (i : Fin 2) (k : Freq) : ℝ := if k = 0 then 0 else if k i = 0 then 1 else 0

theorem perp_weight (i : Fin 2) : Weight (perpendicular i) := by
  refine ⟨fun k => by simp [perpendicular], 1, ?_⟩
  intro k
  unfold perpendicular
  split
  · norm_num
  · split <;> norm_num

def colX (f : H 2) := mult (perpendicular 1) f
def rowY (f : H 2) := mult (perpendicular 0) f

private theorem scalar_limit (a b : ℝ) (h : a^2 + b^2 = 1) :
    Tendsto (fun L : ℝ => a^2 * (1+L^2*(2*a*b)^2)⁻¹) atTop
      (𝓝 (if b = 0 then 1 else 0)) := by
  by_cases hb : b = 0
  · subst b
    have hh : a^2 = 1 := by linarith
    simp [hh]
  rw [ite_eq_right hb]
  by_cases ha : a = 0
  · simp [ha]
  have hp : 0 < (2*a*b)^2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  have hh : Tendsto (fun L : ℝ => 1+L^2*(2*a*b)^2) atTop atTop := by
    apply tendsto_atTop_mono _ ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop hp)
    intro L
    linarith
  simpa only [Function.comp_def, mul_zero] using
    ((tendsto_inv_atTop_zero.comp hh).const_mul (a^2))

theorem sample_ax_limit (k : Freq) :
    Tendsto (fun L => sample (ax L) k) atTop (𝓝 (perpendicular 1 k)) := by
  by_cases hk : k = 0
  · simp [hk,sample,perpendicular]
  simp only [sample_at _ hk, ax_apply, cutoff_apply, Q_apply, perpendicular,
    ite_eq_right hk, ← normal_zero_iff hk]
  exact scalar_limit _ _ (unit_eq _)

theorem sample_ay_limit (k : Freq) :
    Tendsto (fun L => sample (ay L) k) atTop (𝓝 (perpendicular 0 k)) := by
  by_cases hk : k = 0
  · simp [hk,sample,perpendicular]
  simp only [sample_at _ hk, ay_apply, cutoff_apply, Q_apply, perpendicular,
    ite_eq_right hk, ← normal_zero_iff hk]
  rw [show 2*(normal k).val 0*(normal k).val 1 =
      2*(normal k).val 1*(normal k).val 0 by ring]
  exact scalar_limit _ _ (by rw [add_comm, unit_eq])

theorem act_ax_limit (f : H 2) : Tendsto (fun L => act (ax L) f) atTop (𝓝 (colX f)) := by
  refine mult_tendsto (a := fun L => sample (ax L)) (C := 1)
    (fun _ => sample_weight _) (perp_weight 1) ?_ sample_ax_limit _
  intro L k
  by_cases hk : k = 0
  · simp [hk,sample]
  rw [sample_at _ hk]
  obtain ⟨h₁,h₂,h₃⟩ := admissible_axes L (normal k)
  rw [abs_of_nonneg h₁]
  linarith

theorem act_ay_limit (f : H 2) : Tendsto (fun L => act (ay L) f) atTop (𝓝 (rowY f)) := by
  refine mult_tendsto (a := fun L => sample (ay L)) (C := 1)
    (fun _ => sample_weight _) (perp_weight 0) ?_ sample_ay_limit _
  intro L k
  by_cases hk : k = 0
  · simp [hk,sample]
  rw [sample_at _ hk]
  obtain ⟨h₁,h₂,h₃⟩ := admissible_axes L (normal k)
  rw [abs_of_nonneg h₂]
  linarith

variable {S : Set (T 2)} (hS : MeasurableSet S)

def axisResidual : ℝ :=
  9 + 27*volume.real S + 175*⟪mark hS,colX (mark hS)⟫_ℝ +
    5175*⟪mark hS,rowY (mark hS)⟫_ℝ +
    7500*⟪mask hS (colX (mark hS)),mask hS (rowY (mark hS))⟫_ℝ

theorem mass_tendsto : Tendsto (fun L => μ (cellData hS) (cutoff L)) atTop
    (𝓝 ⟪mark hS, colX (mark hS) + rowY (mark hS)⟫_ℝ) := by
  simp only [← ax_add_ay, μ,cellData,act_add]
  exact tendsto_const_nhds.inner ((act_ax_limit _).add (act_ay_limit _))

theorem residual_tendsto : Tendsto (fun L => residual (cellData hS) (ax L) (ay L)) atTop
    (𝓝 (axisResidual hS)) := by
  have hx := act_ax_limit (mark hS)
  have hy := act_ay_limit (mark hS)
  have h₀ : Tendsto (fun _ : ℝ => mark hS) atTop (𝓝 (mark hS)) := tendsto_const_nhds
  have h₁ := ((mask hS).continuous.tendsto _).comp hx
  have h₂ := ((mask hS).continuous.tendsto _).comp hy
  exact ((tendsto_const_nhds.add ((h₀.inner hx).const_mul 175)).add
    ((h₀.inner hy).const_mul 5175)).add ((h₁.inner h₂).const_mul 7500)

theorem axis_obstruction (h : response S ∈ closure (convexHull ℝ treeLaws)) :
    1/225 ≤ axisResidual hS := by
  obtain ⟨D,hD,ho,hf⟩ := closed_hull_subset h
  exact test_limit hD (cell_regular hS) hf (cell_fits hS) ho
    (mass_tendsto hS) (residual_tendsto hS)

end Milton.P5
