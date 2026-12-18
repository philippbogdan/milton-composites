import Milton.P4.Control

/-!
A uniform square-tail estimate for the geometric field W. The
conditional variance bound holds at every intermediate mixture.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β : ℝ} {s : Sample (Label b)}

def sqTail (R x : ℝ) : ℝ := if R ≤ x then x^2 else 0

theorem sqTail_nonneg (R x : ℝ) : 0 ≤ sqTail R x := by
  unfold sqTail
  split <;> positivity

theorem sqTail_le (R x : ℝ) : sqTail R x ≤ x^2 := by
  unfold sqTail
  split <;> simp [sq_nonneg]

theorem sqTail_zero {R x : ℝ} (h : x < R) : sqTail R x = 0 := by simp [sqTail, h.not_ge]

theorem sqTail_sq {R x : ℝ} (h : R ≤ x) : sqTail R x = x^2 := by simp [sqTail, h]

theorem sqTail_shift {V : Type} [SeminormedAddCommGroup V] {R : ℝ}
    {M : V} (hM : ‖M‖ ≤ R) (A : V) : sqTail (2*R) ‖A‖ ≤ 4*‖A-M‖^2 := by
  rcases lt_or_ge ‖A‖ (2*R) with h|h
  · rw [sqTail_zero h]
    positivity
  rw [sqTail_sq h, show 4*‖A-M‖^2 = (2*‖A-M‖)^2 by ring]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_norm_le A M]) _

theorem Balanced.w_tail (h : Balanced t s) {L : ℝ} (hL : 0 < L) :
    s.E (fun i => sqTail (2*L) ‖i.W‖) ≤ (4/L^2) * ((1-b)*b) := by
  rw [← h.w_norm, ← E_mul]
  apply Sample.cut_le (data := W) (Layer.hereditary t)
    (passage_lt continuous_norm L) _ _ h.layer
  · rw [h.w, norm_zero]
    exact hL
  · intro i _ hi
    rw [sqTail_zero (by linarith : ‖i.W‖ < 2*L)]
    positivity
  · intro u hu he
    have hE := hu.laws.valid
    have hx := hE.mono fun i => sqTail_shift he.le (W i)
    rw [E_mul] at hx
    have hy : L^2 ≤ u.E (fun i => ‖i.W‖^2) := by rw [← he]; exact hE.norm_sq_E_le W
    rw [E_mul]
    refine hx.trans ((mul_le_mul_of_nonneg_left hu.w_variance_le (by norm_num)).trans ?_)
    rw [mul_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < L^2)]
    gcongr

theorem Sample.Valid.core_absent (hs : s.Valid) (hz : s.E χ = 0) (F : Label b → ℝ) :
    s.E (fun i => i.χ * F i) = 0 := by
  have h := hs.cauchy χ F
  simp only [χ_sq, hz, zero_mul] at h
  nlinarith

end Milton.P4
