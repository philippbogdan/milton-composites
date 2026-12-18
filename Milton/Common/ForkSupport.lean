import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The comparison function for the four-rectangle obstruction. A point of
the raised quadratic admits an affine minorant along each coordinate.
The proof checks its slope in the central interval and continues the
minorant beyond each endpoint using the two linear tails.
-/

noncomputable section
namespace Milton.Fork

def bump (p d : ℝ) : ℝ :=
  if |p| ≤ 10 then max (20 * |p|) (100 + p^2 - d) else 20 * |p|

theorem base_le (p d : ℝ) : 20 * |p| ≤ bump p d := by
  unfold bump
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem quad_le {p d : ℝ} (hp : |p| ≤ 10) :
    100 + p^2 - d ≤ bump p d := by
  rw [bump, ite_eq_left hp]
  exact le_max_right _ _

theorem bump_of_far {p d : ℝ} (hd : 100 ≤ d) :
    bump p d = 20 * |p| := by
  rw [bump]
  split
  next hp =>
    rw [max_eq_left]
    nlinarith only [sq_abs p, hd, mul_nonneg (abs_nonneg p) (sub_nonneg.mpr hp), abs_nonneg p]
  · rfl

private theorem base_support (p s : ℝ) :
    ∃ a, ∀ h : ℝ, 20 * |p| + a * h ≤ 20 * |p + s*h| := by
  rcases le_total 0 p with hp | hp
  · refine ⟨20 * s, ?_⟩
    intro h
    rw [abs_of_nonneg hp]
    linarith only [le_abs_self (p + s*h)]
  · refine ⟨-20 * s, ?_⟩
    intro h
    rw [abs_of_nonpos hp]
    linarith only [neg_le_abs (p + s*h)]

/-- Parameterize the coordinate by the change in the polynomial. The
normalized component a changes at rate z with |z| ≤ 1. The remaining
squared length b stays constant. -/
private theorem raised_support {p a b z : ℝ}
    (hb : 0 ≤ b) (hz : |z| ≤ 1) (hp : |p| ≤ 10)
    (h : 20 * |p| ≤ 100 + p^2 - (a^2 + b)) (q : ℝ) :
    100 + p^2 - (a^2 + b) + 2*(p-a*z)*(q-p) ≤
      bump q ((a + z*(q-p))^2 + b) := by
  have ha : |a| ≤ 10 - |p| := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hp)
    nlinarith only [sq_abs a, sq_abs p, h, hb]
  have hm : |p-a*z| ≤ 10 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [ha, mul_le_mul_of_nonneg_left hz (abs_nonneg a)]
  have hz' : 0 ≤ 1 - z^2 := by
    nlinarith only [sq_abs z, (sq_le_sq₀ (abs_nonneg z) zero_le_one).2 hz]
  have lower (y : ℝ) : 100 + p^2 - (a^2 + b) + 2*(p-a*z)*(y-p) ≤
      100 + y^2 - ((a + z*(y-p))^2 + b) := by
    linarith only [mul_nonneg hz' (sq_nonneg (y-p))]
  by_cases hq : |q| ≤ 10
  · exact (lower q).trans (quad_le hq)
  apply le_trans _ (base_le q _)
  rw [abs_le] at hm hq
  by_cases hq' : 10 ≤ q
  · linarith only [lower 10, hb, sq_nonneg (a + z*(10-p)), le_abs_self q,
      mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hq')]
  · have hq'' : q ≤ -10 := le_of_not_ge (fun h' => hq ⟨h', le_of_not_ge hq'⟩)
    linarith only [lower (-10), hb, sq_nonneg (a + z*(-10-p)), neg_le_abs q,
      mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hq'')]

theorem support (p a b s c : ℝ) (hb : 0 ≤ b) (hc : 0 < c)
    (hs : a^2 + b ≤ 100 → c ≤ |s|) :
    ∃ u, ∀ h : ℝ, bump p (a^2 + b) + u*h ≤ bump (p+s*h) ((a+c*h)^2 + b) := by
  by_cases he : bump p (a^2 + b) = 20 * |p|
  · obtain ⟨u, hu⟩ := base_support p s
    refine ⟨u, fun h => ?_⟩
    rw [he]
    exact (hu h).trans (base_le _ _)
  have hd : a^2+b ≤ 100 := le_of_not_ge (fun hg => he (bump_of_far hg))
  have hp : |p| ≤ 10 := by
    by_contra h
    exact he (by rw [bump, ite_eq_right h])
  have hq : 20 * |p| ≤ 100 + p^2 - (a^2+b) := by
    by_contra h
    exact he (by rw [bump, ite_eq_left hp, max_eq_left (le_of_not_ge h)])
  have hs' := lt_of_lt_of_le hc (hs hd)
  have hz : |c/s| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_one hs']
    exact hs hd
  refine ⟨2*(p-a*(c/s))*s, fun h => ?_⟩
  have hs0 := abs_pos.mp hs'
  have hc' : c / s * (p + s*h - p) = c*h := by field_simp; ring
  have h' := raised_support hb hz hp hq (p+s*h)
  rw [hc'] at h'
  rw [bump, ite_eq_left hp, max_eq_right hq]
  linarith only [h']

def P (x y z : ℝ) : ℝ := -x*y + 9*x*z + 8*y*z - 12*x + 24*y - 36*z

def D (x y z : ℝ) : ℝ := ((20/3)*x)^2 + ((40/3)*y)^2 + (20*z)^2

def B (x y z : ℝ) : ℝ := bump (P x y z) (D x y z)

private theorem coords {x y z : ℝ} (h : D x y z ≤ 100) :
    |x| ≤ 3/2 ∧ |y| ≤ 3/4 ∧ |z| ≤ 1/2 ∧ (9*x+8*y)^2 ≤ 873/4 := by
  unfold D at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [h, sq_abs x, sq_nonneg y, sq_nonneg z]
  · apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [h, sq_abs y, sq_nonneg x, sq_nonneg z]
  · apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [h, sq_abs z, sq_nonneg x, sq_nonneg y]
  · nlinarith only [h, sq_nonneg (4*x-18*y), sq_nonneg z]

theorem alongX (x y z : ℝ) : ∃ u, ∀ h, B x y z + u*h ≤ B (x+h) y z := by
  obtain ⟨u, hu⟩ := support (P x y z) ((20/3)*x) (((40/3)*y)^2 + (20*z)^2)
    (-y+9*z-12) (20/3) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    (by
      intro h
      rw [← add_assoc] at h
      obtain ⟨_,hy,hz,_⟩ := coords (x := x) (y := y) (z := z) h
      linarith only [(abs_le.mp hy).1, (abs_le.mp hz).2, neg_le_abs (-y+9*z-12)])
  refine ⟨u, fun h => ?_⟩
  rw [B, B, D, D, show P (x+h) y z = P x y z + (-y+9*z-12)*h from by unfold P; ring]
  simpa only [add_assoc, mul_add] using hu h

theorem alongY (x y z : ℝ) : ∃ u, ∀ h, B x y z + u*h ≤ B x (y+h) z := by
  obtain ⟨u, hu⟩ := support (P x y z) ((40/3)*y) (((20/3)*x)^2 + (20*z)^2)
    (-x+8*z+24) (40/3) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    (by
      intro h
      rw [← add_assoc, add_comm ((((40:ℝ)/3)*y)^2)] at h
      obtain ⟨hx,_,hz,_⟩ := coords (x := x) (y := y) (z := z) h
      linarith only [(abs_le.mp hx).2, (abs_le.mp hz).1, le_abs_self (-x+8*z+24)])
  refine ⟨u, fun h => ?_⟩
  rw [B, B, D, D, show P x (y+h) z = P x y z + (-x+8*z+24)*h from by unfold P; ring]
  rw [add_comm ((((20:ℝ)/3)*x)^2) ((((40:ℝ)/3)*y)^2),
      add_comm ((((20:ℝ)/3)*x)^2) ((((40:ℝ)/3)*(y+h))^2)]
  simpa only [add_assoc, mul_add] using hu h

theorem alongZ (x y z : ℝ) : ∃ u, ∀ h, B x y z + u*h ≤ B x y (z+h) := by
  obtain ⟨u, hu⟩ := support (P x y z) (20*z) (((20/3)*x)^2 + ((40/3)*y)^2)
    (9*x+8*y-36) 20 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    (by
      intro h
      rw [add_comm] at h
      obtain ⟨_,_,_,hs⟩ := coords (x := x) (y := y) (z := z) h
      nlinarith only [hs, sq_nonneg (9*x+8*y-16), neg_le_abs (9*x+8*y-36)])
  refine ⟨u, fun h => ?_⟩
  rw [B, B, D, D, show P x y (z+h) = P x y z + (9*x+8*y-36)*h from by unfold P; ring]
  rw [add_comm _ ((20*z)^2), add_comm _ ((20*(z+h))^2)]
  simpa only [mul_add] using hu h

theorem root (x : ℝ) : 100 ≤ B x 0 0 := by
  by_cases h : |P x 0 0| ≤ 10
  · apply le_trans _ (quad_le (d := D x 0 0) h)
    unfold P D
    nlinarith only [sq_nonneg x]
  · apply le_trans _ (base_le (P x 0 0) _)
    linarith only [lt_of_not_ge h]

theorem terminal {x y z : ℝ} (h : x+y+z = -11 ∨ x+y+z = 14) :
    B x y z = 20*|P x y z| := by
  apply bump_of_far
  by_contra! h'
  obtain ⟨hx,hy,hz,_⟩ := coords h'.le
  rw [abs_le] at hx hy hz
  rcases h with h | h <;> linarith

end Milton.Fork
