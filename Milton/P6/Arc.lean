import Milton.Targets.P6Ideal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The Bergman-Milton arc at quarter volume and its seven earlier points. -/
noncomputable section
namespace Milton.P6

theorem half_onArc : onArc (1/4) (1/2) := by norm_num [onArc]

theorem hist_marks {u : ℝ} (hu : u ∈ hist) : onArc (1/4) u ∧ 1/2 ≠ u := by
  simp [hist] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [onArc]

/-- No singular denominator on the relevant parameter interval, even for
nonreal ratios whose real part is negative. -/
theorem arc_ne_zero (z : ℂ) (hz : slit z) (u : ℝ) (hu : onArc (1/4) u) :
    1 + (u : ℂ) * (z - 1) ≠ 0 := by
  have hp : 0 < u := by unfold onArc at hu; linarith [hu.1]
  have hq : u < 1 := by unfold onArc at hu; linarith [hu.2]
  intro h
  rcases hz with hz | hz
  · have hr := congrArg Complex.re h
    simp [Complex.mul_re] at hr
    linarith [mul_pos hp hz]
  · have hi := congrArg Complex.im h
    simp [Complex.mul_im] at hi
    exact hi.elim hp.ne' hz

/-- For any one nontrivial admissible measurement the parameter is unique.
This includes the lossy, nonreal contrasts used to draw the arc. -/
theorem K_injective {z : ℂ} (hz : slit z) (h1 : z ≠ 1) {u v : ℝ}
    (hu : onArc (1/4) u) (hv : onArc (1/4) v)
    (he : K (1/4) u z = K (1/4) v z) : u = v := by
  have hs : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hnum : ((1/4 : ℝ) : ℂ) * (1 - ((1/4 : ℝ) : ℂ)) * (z - 1)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  unfold K at he
  have hc := (div_eq_div_iff (mul_ne_zero h3 (arc_ne_zero z hz u hu))
    (mul_ne_zero h3 (arc_ne_zero z hz v hv))).mp (sub_right_injective he)
  have hd := mul_left_cancel₀ h3 (mul_left_cancel₀ hnum hc)
  exact Complex.ofReal_injective (mul_right_cancel₀ hs (add_left_cancel hd.symm))

theorem arc : Arc := by
  refine ⟨half_onArc, arc_ne_zero, ?_⟩
  intro z hz h1 u hu he
  exact (hist_marks hu).2 (K_injective hz h1 half_onArc (hist_marks hu).1 he)

open Complex

/-- With phases −1+i and 1+i the normalized ratio is i. -/
theorem absorption_ratio : (-1 + I) / (1 + I) = I := by
  have h : 1 + I ≠ 0 := by
    intro he
    simpa using congrArg Complex.re he
  rw [div_eq_iff h, mul_add, mul_one, I_mul_I, add_comm]

/-- Absorbed loss, in the physical units of the second phase. -/
theorem absorption_formula (u : ℝ) :
    ((1 + I) * K (1/4) u I).im = 1 + 1/(8*((1-u)^2 + u^2)) := by
  norm_num [K, pow_two, Complex.div_re, Complex.div_im, Complex.mul_re,
    Complex.mul_im, Complex.normSq_apply]
  ring_nf
  rw [show 9 - u * 18 + u ^ 2 * 18 = 9*(1-u*2+u^2*2) by ring, mul_inv_rev]
  ring

/-- For these phases the new point is the unique highest point of
this arc. No upper bound for the entire closure is assumed here. -/
theorem unique_top (u : ℝ) :
    ((1 + I) * K (1/4) u I).im ≤ 5/4 ∧
    (((1 + I) * K (1/4) u I).im = 5/4 ↔ u = 1/2) := by
  rw [absorption_formula]
  have hd : 0 < 8*((1-u)^2 + u^2) := by nlinarith [sq_nonneg (2*u-1)]
  constructor
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    nlinarith [sq_nonneg (2*u-1)]
  · rw [← eq_sub_iff_add_eq', div_eq_iff hd.ne']
    constructor
    · intro h
      nlinarith [sq_nonneg (u-1/2)]
    · rintro rfl
      norm_num

end Milton.P6
