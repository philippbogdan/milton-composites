import Milton.P4.ProfileBounds
import Milton.P4.ProfileDerivatives
import Milton.P4.Spectrum

/-!
# The stress of the background profile

A quadratic gap on the first axis comes from the product of the two
amplitudes. The transverse diagonal terms stay uniformly positive. In
their quadratic form the last two off-diagonal terms complete a square.
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Matrix
variable {x y z k p q m : ℝ}

private theorem product_identity (x : ℝ) :
    A c x * A (-c) x =
      (a - d x)^2 + (2*(a-d x)*(1+a) - (1+a)^2) * (v c x)^2 -
        (1+a)^2 * ((v c x)^4 + (v c x)^6) := by
  have h : v (-c) x = -v c x := by unfold v; ring
  unfold A H
  rw [h]
  ring

private theorem amplitude_gap (hx : |x| ≤ 1) :
    c^2 * x^2 / 128 ≤ a^2 - A c x * A (-c) x := by
  have hd := d_bounds hx
  have hp : 0 ≤ d x := le_trans (by positivity) hd.1
  have hu : d x ≤ 1/10 :=
    hd.2.trans ((mul_le_of_le_one_right (by positivity) (abs_power hx 6)).trans
      (by norm_num [c]))
  have hw : 1/128 ≤ x^4 + (1-x^4)^6/2 := by
    rcases le_total (1/2 : ℝ) (x^4) with h|h
    · linarith only [h, show 0 ≤ (1-x^4)^6 by positivity]
    · have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
        (show 1/2 ≤ 1-x^4 by linarith only [h]) 6
      linarith only [h', show 0 ≤ x^4 by positivity]
  calc
    _ ≤ d x + (v c x)^2/2 := by
      unfold v
      linarith only [hd.1, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ c^2 * x^2)]
    _ ≤ _ := by
      rw [product_identity]
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hu hp, hp,
        mul_nonneg hp (sq_nonneg (v c x)), sq_nonneg (v c x),
        show 0 ≤ (v c x)^4 by positivity, show 0 ≤ (v c x)^6 by positivity]

private theorem curvature_gap (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (y^2 + z^2)/5 ≤ 1 - V'' y * V'' z := by
  have h (u : ℝ) (hu : |u| ≤ 1) : 2/5*u^2 ≤ 1 - (V'' u)^2 := by
    have hh := V''_bounds hu
    have hv : 0 ≤ 1 - V'' u := by linarith only [hh.2, sq_nonneg u]
    linarith only [hh.2,
      mul_le_mul_of_nonneg_right hh.1 hv]
  linarith only [h y hy, h z hz, sq_nonneg (V'' y - V'' z)]

private theorem first_gap (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    c^2 * x^2 / 128 + (y^2 + z^2)/16 ≤
      a^2 - (A c x * V'' y) * (A (-c) x * V'' z) := by
  have h₁ := (A_range (abs_of_pos c_pos) hx).1
  have h₂ := (A_range (show |-c| = c by rw [abs_neg, abs_of_pos c_pos]) hx).1
  have hp : 2/5 ≤ A c x * A (-c) x :=
    le_trans (by norm_num) (mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁]))
  have hk := mul_le_mul (curvature_gap hy hz) hp (by norm_num)
    ((show 0 ≤ (y^2+z^2)/5 by positivity).trans (curvature_gap hy hz))
  linarith only [hk, amplitude_gap hx, sq_nonneg y, sq_nonneg z]

private theorem trans_bounds (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    -2/5 ≤ A k x * V'' y ∧ A k x * V'' y ≤ 651/1000 := by
  have hA := A_range hk hx
  have hv := V''_bounds hy
  have h₀ : 0 ≤ A k x := by linarith only [hA.1]
  constructor
  · linarith only [hA.2, mul_le_mul_of_nonneg_left hv.1 h₀]
  · have h₁ : V'' y ≤ 1 := by linarith only [hv.2, sq_nonneg y]
    exact (mul_le_of_le_one_right h₀ h₁).trans hA.2

private theorem long_bounds (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    let p := R'' x + A'' c x * V y + A'' (-c) x * V z - 1;
    -1001/1000 ≤ p ∧ p ≤ 16/25 := by
  have h (k y : ℝ) (hk : |k| = c) (hy : |y| ≤ 1) :
      |A'' k x * V y| ≤ 1/2000 := by
    rw [abs_mul, abs_of_nonneg (V_bounds hy).1]
    refine (mul_le_of_le_one_right (abs_nonneg _) ((V_bounds hy).2.trans
      (sq_bound hy))).trans ?_
    exact (A''_bound hk hx).trans (by norm_num [c])
  have h₁ := abs_le.mp (h c y (abs_of_pos c_pos) hy)
  have h₂ := abs_le.mp (h (-c) z (by rw [abs_neg, abs_of_pos c_pos]) hz)
  have hR := R''_bounds hx
  dsimp only
  constructor <;> linarith only [h₁,h₂,hR,show 0 ≤ x^4 by positivity]

private theorem diagonal_gap (hp : -1001/1000 ≤ p ∧ p ≤ 16/25)
    (hq : -2/5 ≤ q ∧ q ≤ 651/1000) : 1/200 ≤ a^2 - p*q := by
  unfold a
  rcases le_total 0 p with h|h
  · linarith only [mul_le_mul_of_nonneg_left hq.2 h, hp.2]
  · linarith only [mul_le_mul_of_nonpos_left hq.1 h, hp.1]

private theorem small_cross (hk : |k| = c) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hq : -2/5 ≤ q ∧ q ≤ 651/1000) : |A' k x * V' y * q| ≤ |y|/1000 := by
  have h₁ : |A' k x| ≤ 1/1000 := (A'_bound hk hx).trans (by norm_num [c])
  have h₂ : |q| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hq]
  rw [abs_mul, abs_mul]
  apply (mul_le_of_le_one_right (by positivity) h₂).trans
  linarith only [mul_le_mul h₁ (V'_bounds hy) (abs_nonneg _) (by norm_num)]

private theorem cross_control (hm : |m| ≤ |y|/1000) (u v : ℝ) :
    0 ≤ y^2/1000 * u^2 + 2*m*u*v + v^2/1000 := by
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ |u| * |v| by positivity)
  have h₁ : -(m*u*v) ≤ |m| * |u| * |v| := by
    rw [← abs_mul, ← abs_mul]
    exact neg_le_abs _
  have h₂ := sq_nonneg (|y| * |u| - |v|)
  rw [sub_sq, mul_pow, sq_abs, sq_abs, sq_abs] at h₂
  linarith only [h,h₁,h₂]

private theorem stress_form {D u q r m n y z : ℝ} (hD : D ≤ 1/1000)
    (h₀ : D + (y^2 + z^2)/1000 ≤ a^2 - q*r)
    (h₁ : 1/200 ≤ a^2 - (u-1)*r)
    (h₂ : 1/200 ≤ a^2 - (u-1)*q)
    (hm : |m*r| ≤ |y|/1000) (hn : |n*q| ≤ |z|/1000) :
    Lower (stress (a^2) !![u, m, n; m, 1+q, 0; n, 0, 1+r]) D := by
  intro w
  have h₃ : D + 1/1000 ≤ a^2 - (u-1)*r := by linarith only [hD,h₁]
  have h₄ : D + 1/1000 ≤ a^2 - (u-1)*q := by linarith only [hD,h₂]
  have h₅ := cross_control hm (w 0) (w 1)
  have h₆ := cross_control hn (w 0) (w 2)
  have h₇ := sq_nonneg (n*w 1 - m*w 2)
  simp [stress, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.one_apply]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (w 0)),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (w 1)),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg (w 2)), h₅,h₆,h₇]

private theorem norm_sq_le (w : Vec) :
    ‖w‖^2 ≤ (w 0)^2 + (w 1)^2 + (w 2)^2 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖)
    Finset.univ_nonempty
  have h : ‖w‖ ≤ ‖w i‖ := (pi_norm_le_iff_of_nonempty w).mpr
    fun j => hi j (Finset.mem_univ j)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> norm_num <;> linarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

theorem stress_lower {z : Vec} (hz : z ∈ Potential.cube) :
    Lower (stress (a^2) (1 + Potential.hess potential z)) (c^2/1000 * ‖z‖^2) := by
  have h (i : Fin 3) : |z i| ≤ 1 := abs_le.mpr ⟨hz.1 i,hz.2 i⟩
  have hn : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonempty z).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact h i)
  have hn' : ‖z‖^2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by norm_num)
  have ha := abs_of_pos c_pos
  have hb : |-c| = c := by rw [abs_neg, ha]
  have hp := long_bounds (h 0) (h 1) (h 2)
  have hq := trans_bounds ha (h 0) (h 1)
  have hr := trans_bounds hb (h 0) (h 2)
  rw [hess_potential]
  refine stress_form ?_ ?_ (diagonal_gap hp hr) (diagonal_gap hp hq)
    (small_cross ha (h 0) (h 1) hr) (small_cross hb (h 0) (h 2) hq)
  · exact (mul_le_of_le_one_right (by positivity) hn').trans (by norm_num [c])
  · apply le_trans _ (first_gap (h 0) (h 1) (h 2))
    unfold c
    linarith only [norm_sq_le z, sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

end Milton.P4.Patch.Profile
