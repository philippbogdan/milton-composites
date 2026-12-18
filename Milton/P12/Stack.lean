import Milton.P12.Layers
import Milton.P12.Bound

/-! Exact attainment in a fixed reference stack. -/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain MeasureTheory Set

/-- Shear stress common to both phases. -/
def stress (ℓ : Law) (J γ : ℝ) := Real.sqrt J * γ / (1 / 4 + g ℓ J)

variable {J c : ℝ}

theorem stress_identity (ℓ : Law) (hJ : 0 < J) (γ : ℝ) :
    stress ℓ J γ * (1 / 4 + g ℓ J) = Real.sqrt J * γ := by
  have := g_pos ℓ hJ
  exact div_mul_cancel₀ _ (by positivity)

theorem branch_param {x : Point} (hx : x ∈ square) :
    branch (x 1) = 4 * param stack x - 1 := by
  rw [branch, Int.fract_eq_self.mpr (hx 1)]
  by_cases ht : x 1 < 1 / 2 <;> norm_num [param, stack, hx, ht]

theorem exact_shear (ℓ : Law) (hJ : 0 < J) (γ : ℝ) {x : Point} (hx : x ∈ square) :
    layerField J γ (stress ℓ J γ / 4) x =
      shearMatrix J (stress ℓ J γ * (param stack x + g ℓ J)) := by
  rw [layerField, branch_param hx, ← stress_identity ℓ hJ γ]
  congr 1
  ring

theorem shear_energy (ℓ : Law) (hJ : 0 < J) (s c : ℝ) :
    density ℓ c (shearMatrix J s) = h J + s^2 / (2 * (c + g ℓ J)) := by
  unfold density
  rw [shear_det hJ]
  simp [shearMatrix]

theorem stack_energy (ℓ : Law) (hJ : 0 < J) (γ : ℝ) {x : Point} (hx : x ∈ square) :
    energy ℓ stack (layerField J γ (stress ℓ J γ / 4)) x =
      h J + stress ℓ J γ ^ 2 / 2 * (param stack x + g ℓ J) := by
  change density _ (param stack x) _ = _
  rw [exact_shear ℓ hJ γ hx, shear_energy ℓ hJ]
  have hd := add_pos_of_nonneg_of_pos (param_nonneg stack x) (g_pos ℓ hJ)
  field_simp

theorem stack_value (ℓ : Law) (hJ : 0 < J) (γ : ℝ) :
    h J + stress ℓ J γ ^ 2 / 2 * (1 / 4 + g ℓ J) = bound ℓ J γ := by
  rw [← bound_support ℓ hJ γ]
  change _ = h J + _ * (J - J) + stress ℓ J γ * (Real.sqrt J * γ) -
    stress ℓ J γ ^ 2 / 2 * (1 / 4 + g ℓ J)
  rw [sub_self, mul_zero, ← stress_identity ℓ hJ γ]
  ring

theorem attained (ℓ : Law) (hJ : 0 < J) (γ : ℝ) :
    bound ℓ J γ ∈ costs ℓ stack J γ := by
  have h₁ := ((moment_param stack_layout).add (moment_const (g ℓ J))).mul
    (stress ℓ J γ ^ 2 / 2)
  have h₂ := (moment_const (h J)).add h₁
  rw [stack_value ℓ hJ γ] at h₂
  have hm : Moment (energy ℓ stack (layerField J γ (stress ℓ J γ / 4))) (bound ℓ J γ) :=
    h₂.congr ((ae_restrict_mem square_meas).mono fun _ hx => (stack_energy ℓ hJ γ hx).symm)
  exact ⟨_, _, layers_admissible hJ γ (stress ℓ J γ / 4), hm.1, hm.2.symm⟩

theorem minimum_stack (ℓ : Law) (hJ : 0 < J) (γ : ℝ) :
    IsLeast (costs ℓ stack J γ) (bound ℓ J γ) :=
  ⟨attained ℓ hJ γ, fun _ hr => lower ℓ hJ stack_layout hr⟩

end Milton.P12
