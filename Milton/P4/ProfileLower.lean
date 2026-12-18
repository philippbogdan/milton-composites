import Milton.P4.Spectrum
import Mathlib.Tactic.FieldSimp

/-!
A lower bound for a symmetric block with a diagonal transverse part.
After completing the two squares, each shifted coordinate can absorb
one quarter of the longitudinal lower bound.
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Matrix

private theorem lower_leg {d y v : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 3/5 ≤ y) (hv : |v| ≤ 1/2) (X Y : ℝ) :
    d/8 * Y^2 ≤ y*Y^2 + 2*v*X*Y + (v^2/y)*X^2 + d/4 * X^2 := by
  have hy' : 0 < y := by linarith
  have hr : |v/y| ≤ 1 := by
    rw [abs_div, abs_of_pos hy', div_le_iff₀ hy']
    linarith
  have ht : ((v/y)*X)^2 ≤ X^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [sq_abs (v/y), abs_nonneg (v/y)])
  have he : Y^2 ≤ 2*(Y+(v/y)*X)^2 + 2*X^2 := by
    linarith [sq_nonneg (Y+2*((v/y)*X))]
  have hs : y*(Y+(v/y)*X)^2 = y*Y^2 + 2*v*X*Y + (v^2/y)*X^2 := by
    field_simp
    ring
  rw [← hs]
  linarith only [mul_le_mul_of_nonneg_left he hd,
    mul_le_mul_of_nonneg_right (show d/4 ≤ y by linarith) (sq_nonneg (Y+(v/y)*X))]

theorem lower_first {u v w y z d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 3/5 ≤ y) (hz : 3/5 ≤ z) (hv : |v| ≤ 1/2) (hw : |w| ≤ 1/2)
    (h : u-v^2/y-w^2/z ≥ d) :
    Lower !![u,v,w;v,y,0;w,0,z] (d/8) := by
  intro a
  have hj := mul_le_mul_of_nonneg_right h (sq_nonneg (a 0))
  have hk := lower_leg hd hd' hy hv (a 0) (a 1)
  have hl := lower_leg hd hd' hz hw (a 0) (a 2)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith only [hj,hk,hl,mul_nonneg hd (sq_nonneg (a 0))]

end Milton.P4.Patch.Profile
