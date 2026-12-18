import Milton.P14.Translation
import Milton.Common.LayerCells
import Milton.Common.Supports

/-!
Complete a scalar square in the hydrostatic coordinate. The affine terms
have a fixed average because the trial has the prescribed mean and the
two phases have their prescribed exact volumes.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds MeasureTheory Set
open scoped InnerProductSpace Classical

variable {d : ℕ} {K : Lattice d} {σ : Sign} {z : Wave d} {A : Set (T d)}
    {f x y a b m s κ μ : ℝ}

theorem tangent_le (ha : 0 < a) (hs : 0 < s) (hb : m ≤ b) (hxy : x^2 ≤ y)
    (u : ℝ) : 2*u*x + m*y - (m+s)*x^2 - u^2 / (a+s) ≤ a*x^2 + b*(y-x^2) := by
  have h₁ : 2*u*x - (a+s)*x^2 ≤ u^2 / (a+s) := by
    rw [le_div_iff₀ (add_pos ha hs)]
    nlinarith [sq_nonneg ((a+s)*x - u)]
  linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hxy)]

theorem local_tangent (hd : 0 < d) (hk : 0 < κ) (hs : 0 < s)
    (hm : m ≤ power σ (2*μ)) (u : ℝ) (F : V d) :
    2*u*hydroCoord F + m*⟪F,F⟫_ℝ - (m+s)*(hydroCoord F)^2 -
      u^2 / (power σ (d*κ)+s) ≤ isoCost κ μ σ F := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hF : hydroCoord F ^ 2 ≤ ⟪F,F⟫_ℝ := by
    rw [hydroCoord_sq, div_le_iff₀ hd', mul_comm]
    exact trace_sq_le _
  simp only [isoCost, ← hydroCoord_sq]
  exact tangent_le (power_pos σ (mul_pos hd' hk)) hs hm hF u

theorem square_average (a b f s : ℝ) (u : ℝ)
    (hu : u = shifted f a b s + s) :
    u^2 / (b+s) + (u^2 / (a+s) - u^2 / (b+s))*f = u := by
  let v := f / (a+s) + (1-f) / (b+s)
  have he : u = v⁻¹ := by simpa only [shifted, sub_add_cancel] using hu
  calc
    _ = u^2 * v := by unfold v; ring
    _ = u := by
      rw [he, sq, mul_assoc]
      by_cases h : v = 0
      · simp [h]
      · rw [inv_mul_cancel₀ h, mul_one]

def tangentField (z : Wave d) (A : Set (T d)) (u m s a b : ℝ) (t : T d) : ℝ :=
  2*u*hydroCoord (z t) + m*⟪z t,z t⟫_ℝ - (m+s)*(hydroCoord (z t))^2 -
    (u^2 / (b+s) + (u^2 / (a+s) - u^2 / (b+s))*mark A t)

theorem tangent_integral (hd : 0 < d) (hz : trial K σ (hydro d) z)
    (hA : NullMeasurableSet A volume) (hf : volume.real A = f)
    (u m s a b : ℝ) (hu : u = shifted f a b s + s) :
    Integrable (tangentField z A u m s a b) volume ∧
    (∫ t, tangentField z A u m s a b t) =
      2*u + m*(∫ t, ⟪z t,z t⟫_ℝ) - (m+s)*(∫ t, hydroCoord (z t)^2) - u := by
  have h₁ := (hydroCoord_integrable hz.continuous).const_mul (2*u)
  have h₂ := (field_sq_integrable hz.continuous).const_mul m
  have h₃ := (hydroCoord_sq_integrable hz.continuous).const_mul (m+s)
  have h₄ := (integrable_mark hA).const_mul (u^2 / (a+s) - u^2 / (b+s))
  have h₅ : Integrable (fun _ : T d => u^2 / (b+s)) volume := integrable_const _
  have ha : Integrable (fun t => 2*u*hydroCoord (z t) + m*⟪z t,z t⟫_ℝ) volume := h₁.add h₂
  have hb : Integrable (fun t => 2*u*hydroCoord (z t) + m*⟪z t,z t⟫_ℝ -
      (m+s)*(hydroCoord (z t))^2) volume := ha.sub h₃
  have hc : Integrable (fun t => u^2 / (b+s) + (u^2 / (a+s) - u^2 / (b+s))*mark A t)
      volume := h₅.add h₄
  refine ⟨hb.sub hc, ?_⟩
  unfold tangentField
  rw [integral_sub hb hc,
    integral_sub ha h₃, integral_add h₁ h₂, integral_add h₅ h₄,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hydroCoord_mean hd hz, integral_mark hA, hf]
  simp only [integral_const, probReal_univ, one_smul, mul_one, square_average a b f s u hu]

variable {κ₁ μ₁ κ₂ μ₂ : ℝ} {W : Density d}

theorem lower_hydro_trial (hd : d = 2 ∨ d = 3) (hk₁ : 0 < κ₁) (hk₂ : 0 < κ₂)
    (hm : 0 < m) (hs : 0 < s) (he : m * excess d σ = s)
    (hm₁ : m ≤ power σ (2*μ₁)) (hm₂ : m ≤ power σ (2*μ₂))
    (hW : twoPhase d κ₁ μ₁ κ₂ μ₂ f W) (hz : trial K σ (hydro d) z)
    (hi : Integrable (fun t => W σ t (z t)) volume) :
    shifted f (power σ (d*κ₁)) (power σ (d*κ₂)) s ≤ ∫ t, W σ t (z t) := by
  have hd' : 0 < d := by omega
  let a := power σ (d*κ₁)
  let b := power σ (d*κ₂)
  let u := shifted f a b s + s
  obtain ⟨A,hA,hf,rfl⟩ := hW
  obtain ⟨hInt,hEval⟩ := tangent_integral hd' hz hA hf u m s a b rfl
  refine le_trans ?_ (integral_mono hInt hi ?_)
  · rw [hEval]
    have h := mul_le_mul_of_nonneg_left (translation_ineq hd hz) hm.le
    rw [← mul_assoc, he] at h
    change shifted f a b s ≤ _
    unfold u
    linarith
  · intro t
    by_cases ht : t ∈ A
    · have hc : u^2/(b+s) + (u^2/(a+s) - u^2/(b+s))*1 = u^2/(a+s) := by ring
      simp only [tangentField, mark, indicator_of_mem ht, ite_eq_left ht, hc]
      exact local_tangent hd' hk₁ hs hm₁ u (z t)
    · simp only [tangentField, mark, indicator_of_notMem ht, ite_eq_right ht, mul_zero, add_zero]
      exact local_tangent hd' hk₂ hs hm₂ u (z t)

end Milton.P14
