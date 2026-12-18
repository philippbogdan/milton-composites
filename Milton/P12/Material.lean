import Milton.Defs.FiniteStrain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Supporting planes for both explicitly specified nonlinear laws. -/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain

def dg : Law → ℝ → ℝ
  | .linear, _ => 1 / 2
  | .root, j => 1 / (2 * Real.sqrt j)

def dh (j : ℝ) : ℝ := 2 * (1 - 1 / j^2) / 9

variable {J j c : ℝ}

theorem g_pos (ℓ : Law) (hj : 0 < j) : 0 < g ℓ j := by
  cases ℓ <;> simp only [g] <;> positivity

theorem h_gap (hJ : 0 < J) (hj : 0 < j) :
    h j - (h J + dh J * (j - J)) = 2 * (j - J)^2 / (9 * j * J^2) := by
  unfold h dh
  field_simp
  ring

theorem h_support (hJ : 0 < J) (hj : 0 < j) :
    h J + dh J * (j - J) ≤ h j := by
  rw [← sub_nonneg, h_gap hJ hj]
  positivity

theorem h_support_strict (hJ : 0 < J) (hj : 0 < j) (hne : j ≠ J) :
    h J + dh J * (j - J) < h j := by
  rw [← sub_pos, h_gap hJ hj]
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

theorem g_support (ℓ : Law) (hJ : 0 < J) (hj : 0 < j) :
    g ℓ j ≤ g ℓ J + dg ℓ J * (j - J) := by
  cases ℓ with
  | linear => simp only [g, dg]; linarith
  | root =>
    simp only [g, dg]
    have hs := Real.sqrt_pos_of_pos hJ
    field_simp
    nlinarith [Real.sq_sqrt hj.le, Real.sq_sqrt hJ.le,
      sq_nonneg (Real.sqrt j - Real.sqrt J)]

/-- A support of the quadratic perspective. -/
theorem perspective_support {d : ℝ} (hd : 0 < d) (u v p q : ℝ) :
    p * u + q * v - (p^2 + q^2) / 2 * d ≤ (u^2 + v^2) / (2 * d) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * d)]
  nlinarith only [sq_nonneg (u - p * d), sq_nonneg (v - q * d)]

/-- This pointwise inequality uses the shear component of Q. The same
constant q will serve both phases at every point. -/
theorem support_density (ℓ : Law) (hJ : 0 < J) (hc : 0 ≤ c)
    (F : Gradient) (hj : 0 < F.det) (q : ℝ) :
    h J + (dh J - q^2 / 2 * dg ℓ J) * (F.det - J) + q * (F 0 1 + F 1 0) -
      q^2 / 2 * (c + g ℓ J) ≤ density ℓ c F := by
  have hq := mul_le_mul_of_nonneg_left (g_support ℓ hJ hj) (sq_nonneg q)
  have hp := perspective_support (add_pos_of_nonneg_of_pos hc (g_pos ℓ hj))
    (F 0 0 - F 1 1) (F 0 1 + F 1 0) 0 q
  unfold density
  linarith only [hp, hq, h_support hJ hj]

theorem bound_support (ℓ : Law) (hJ : 0 < J) (γ : ℝ) :
    let q := Real.sqrt J * γ / (1 / 4 + g ℓ J)
    h J + (dh J - q^2 / 2 * dg ℓ J) * (J - J) + q * (Real.sqrt J * γ) -
      q^2 / 2 * (1 / 4 + g ℓ J) = bound ℓ J γ := by
  dsimp only [bound]
  have hd : 0 < 1 / 4 + g ℓ J := by have := g_pos ℓ hJ; positivity
  rw [sub_self, mul_zero, add_zero]
  field_simp
  rw [Real.sq_sqrt hJ.le]
  ring

end Milton.P12
