import Milton.P14.Parseval
import Milton.P14.Singular

/-!
For the unit hydrostatic experiment, estimate the deviatoric cost in terms
of the mean-square fluctuation of the hydrostatic coordinate.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {K : Lattice d} {σ : Sign} {z : Wave d}

def hydroCoord (F : V d) : ℝ := ⟪hydro d, F⟫_ℝ

theorem hydroCoord_sq (F : V d) : hydroCoord F ^ 2 = trace F ^ 2 / (d : ℝ) := by
  rw [hydroCoord, hydro_inner, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    div_eq_mul_inv, mul_comm]

theorem hydroCoord_integrable (hz : Continuous z) :
    Integrable (fun t => hydroCoord (z t)) volume :=
  (continuous_const.inner hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem hydroCoord_sq_integrable (hz : Continuous z) :
    Integrable (fun t => hydroCoord (z t) ^ 2) volume :=
  ((continuous_const.inner hz).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem field_sq_integrable (hz : Continuous z) :
    Integrable (fun t => ⟪z t, z t⟫_ℝ) volume :=
  (hz.inner hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem hydroCoord_mean (hd : 0 < d) (hz : trial K σ (hydro d) z) :
    (∫ t, hydroCoord (z t)) = 1 := by
  have hi := hz.memLp.integrable (by norm_num)
  unfold hydroCoord
  rw [integral_inner hi, hz.integral, hydro_unit hd]

theorem subtract_hydro (hd : 0 < d) (hz : trial K σ (hydro d) z)
    {A : T d → ℝ} (ha : Integrable A volume) :
    (∫ t, A t - 2 * hydroCoord (z t) + 1) = (∫ t, A t) - 1 := by
  have hb := (hydroCoord_integrable hz.continuous).const_mul (2 : ℝ)
  have hab : Integrable (fun t => A t - 2 * hydroCoord (z t)) volume := ha.sub hb
  rw [integral_add hab (integrable_const _), integral_sub ha hb,
    integral_const_mul, hydroCoord_mean hd hz]
  simp
  ring

theorem fluctuation_identity (hd : 0 < d) (hz : trial K σ (hydro d) z) :
    (∫ t, ⟪z t - hydro d,z t - hydro d⟫_ℝ) = (∫ t, ⟪z t,z t⟫_ℝ) - 1 := by
  rw [← subtract_hydro hd hz (field_sq_integrable hz.continuous)]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hydro_unit hd,
    real_inner_comm (hydro d) (z t), hydroCoord]
  ring

theorem fluctuation_hydro (hd : 0 < d) (hz : trial K σ (hydro d) z) :
    (∫ t, trace (z t - hydro d) ^ 2) = d * ((∫ t, hydroCoord (z t)^2) - 1) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← subtract_hydro hd hz (hydroCoord_sq_integrable hz.continuous),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he := (hydroCoord_sq (z t - hydro d)).symm
  rw [div_eq_iff hd'] at he
  rw [he]
  simp only [hydroCoord, inner_sub_right, hydro_unit hd]
  ring

def excess (d : ℕ) (σ : Sign) := d / traceFactor d σ - 1

theorem translation_ineq (hd : d = 2 ∨ d = 3) (hz : trial K σ (hydro d) z) :
    excess d σ * ((∫ t, hydroCoord (z t)^2) - 1) ≤
      (∫ t, ⟪z t,z t⟫_ℝ) - (∫ t, hydroCoord (z t)^2) := by
  have hd' : 0 < d := by omega
  obtain ⟨B⟩ := loads_nonempty hd
  have hf := fluctuation_trace_le B (trial_iff.mp hz)
  simp only [Pi.sub_apply] at hf
  rw [fluctuation_identity hd' hz, fluctuation_hydro hd' hz] at hf
  have hc := traceFactor_pos (show 2 ≤ d by omega) σ
  have h : d / traceFactor d σ * ((∫ t, hydroCoord (z t)^2) - 1) ≤
      (∫ t, ⟪z t,z t⟫_ℝ) - 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ (traceFactor d σ)]
    exact hf
  unfold excess
  linarith

theorem signed_shift (hd : 2 ≤ d) (σ : Sign) {m : ℝ} (hm : 0 < m) :
    power σ (2*m) * excess d σ = power σ (d * bulkShift d m) := by
  have h₁ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₂ : 1 < (d : ℝ) := by exact_mod_cast hd
  have h₃ := sub_pos.mpr h₂
  cases σ <;> simp only [power, excess, traceFactor, bulkShift] <;> field_simp
  ring

end Milton.P14
