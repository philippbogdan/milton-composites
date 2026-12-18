import Milton.Defs.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar identities for the two extreme bulks. All divisions remain valid
when a phase share is zero or the moduli coincide.
-/

noncomputable section
namespace Milton.P14
open Milton.Bounds Set

variable {f x y s r : ℝ}

theorem shift_denom_pos (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) : 0 < s + f*y + (1-f)*x := by
  have h₁ := hf.1
  have h₂ := sub_nonneg.mpr hf.2
  positivity

theorem shifted_formula (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) :
    shifted f x y s = (x*y + s*(f*x + (1-f)*y)) / (s + f*y + (1-f)*x) := by
  have ha := shift_denom_pos hf hx hy hs
  have he : f/(x+s) + (1-f)/(y+s) = (s + f*y + (1-f)*x) / ((x+s)*(y+s)) := by
    field_simp
    ring
  rw [shifted, he, inv_div, sub_eq_iff_eq_add, div_eq_iff ha.ne', add_mul _ s (s + f*y + (1-f)*x),
    div_mul_cancel₀ _ ha.ne']
  ring

theorem shifted_pos (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) : 0 < shifted f x y s := by
  have h₁ := hf.1
  have h₂ := sub_nonneg.mpr hf.2
  rw [shifted_formula hf hx hy hs]
  positivity

theorem shifted_mul (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) (hr : 0 < r) :
    shifted f (r*x) (r*y) (r*s) = r * shifted f x y s := by
  have ha := shift_denom_pos hf hx hy hs
  have hb := shift_denom_pos hf (mul_pos hr hx) (mul_pos hr hy) (mul_pos hr hs)
  rw [shifted_formula hf (mul_pos hr hx) (mul_pos hr hy) (mul_pos hr hs),
    shifted_formula hf hx hy hs]
  field_simp

theorem shifted_inv (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) :
    shifted f x⁻¹ y⁻¹ s⁻¹ = (shifted f x y s)⁻¹ := by
  have h₁ := hf.1
  have h₂ := sub_nonneg.mpr hf.2
  rw [shifted_formula hf (inv_pos.mpr hx) (inv_pos.mpr hy) (inv_pos.mpr hs),
    shifted_formula hf hx hy hs, inv_div]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

theorem shifted_power (σ : Sign) (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) :
    shifted f (power σ x) (power σ y) (power σ s) = power σ (shifted f x y s) := by
  cases σ
  · rfl
  · exact shifted_inv hf hx hy hs

theorem shifted_swap (f x y s : ℝ) :
    shifted (1-f) y x s = shifted f x y s := by
  rw [shifted, shifted, sub_sub_cancel, add_comm]

theorem host_factor_pos (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) : 0 < 1 + (1-f)*(x-y)/(y+s) := by
  have h : 1 + (1-f)*(x-y)/(y+s) = (s + f*y + (1-f)*x) / (y+s) := by
    field_simp
    ring
  rw [h]
  exact div_pos (shift_denom_pos hf hx hy hs) (add_pos hy hs)

theorem shifted_host (hf : f ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) :
    shifted f x y s = y + f * (x-y) / (1 + (1-f)*(x-y)/(y+s)) := by
  have ha := shift_denom_pos hf hx hy hs
  have h : 1 + (1-f)*(x-y)/(y+s) = (s + f*y + (1-f)*x) / (y+s) := by
    field_simp
    ring
  rw [shifted_formula hf hx hy hs, h, div_div_eq_mul_div, div_eq_iff ha.ne',
    add_mul, div_mul_cancel₀ _ ha.ne']
  ring

end Milton.P14
