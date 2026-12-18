import Milton.P4.DiskCore
import Milton.P4.PencilSum

/-!
At larger scales use the exact off-core identity. On labels whose
largest eigenvalue is below r the real part of the tested eigenvalue
absorbs the W term. All other labels are paid for by the pencil sum.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius

variable {b t β r : ℝ} {s : Sample (Label b)} {z : ℂ} {w : CMat}

theorem large_algebra (hb : 0 < b) (hr : 0 < r) (ht : 0 ≤ t) (hz : 2*r/b ≤ z.re)
    {μ m : ℝ} (hm : μ ≤ m) (v : ℝ) :
    -z.re*t - b⁻¹*(-z.re*μ) + 3*(‖z‖*v) - ‖z‖^2 ≤ 9*v^2 + 9/b^2 * sqTail r m := by
  have hp : 0 < z.re := lt_of_lt_of_le (by positivity) hz
  have hn := Complex.re_le_norm z
  have ha := sq_nonneg (‖z‖ - 6*v)
  have hs := mul_nonneg hp.le ht
  have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ z.re*b⁻¹ by positivity)
  rcases lt_or_ge m r with h|h
  · rw [sqTail_zero h]
    rw [div_eq_mul_inv] at hz
    linarith only [ha, hs, hu, mul_le_mul_of_nonneg_left hz hp.le,
      mul_le_mul_of_nonneg_left h.le (show 0 ≤ z.re*b⁻¹ by positivity),
      pow_le_pow_left₀ hp.le hn 2, sq_nonneg ‖z‖]
  rw [sqTail_sq h, div_eq_mul_inv, ← inv_pow]
  have hm' := hr.trans_le h
  linarith only [ha, hs, hu, mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ b⁻¹*m),
    sq_nonneg (‖z‖ - 2*b⁻¹*m), sq_nonneg ‖z‖, sq_nonneg (b⁻¹*m)]

theorem large_point (hb : 0 < b) (hr : 0 < r) (ht : 0 ≤ t) (hz : 2*r/b ≤ z.re)
    (hw : ‖w‖ = 1) (i : Label b) :
    (ip ((-z) • w) (act (Y t i) w - (-z) • w)).re ≤
      9*‖i.D‖^2 + 9/b^2 * sqTail r i.high := by
  obtain ⟨μ,hm,hW⟩ := i.W_rayleigh w hw
  have h₁ : (ip ((-z) • w) (act i.W w)).re = -z.re*μ := by
    rw [smul_ip, hW]
    simp
  have h₂ : (ip ((-z) • w) (act i.D w)).re ≤ 3 * (‖z‖ * ‖i.D‖) := by
    have h := (le_abs_self _).trans (ip_abs ((-z) • w) (act i.D w))
    rw [norm_smul, norm_neg, hw, mul_one] at h
    have hd := act_norm i.D w
    rw [hw, mul_one] at hd
    apply h.trans
    gcongr
  rw [ip_sub, Complex.sub_re, ip_self_re, norm_smul, norm_neg, hw, mul_one,
    Y, act_add, act_sub, act_smul, act_one, act_smul, ip_add, ip_sub,
    Complex.add_re, Complex.sub_re, eig_work z t hw, ip_smul_real, rsmul_re, h₁]
  linarith only [h₂, large_algebra hb hr ht hz hm ‖i.D‖]

def largeCost (r : ℝ) (i : Label b) : ℝ := 9*offD i + 9/b^2 * wOutside r i

theorem largeCost_nonneg (r : ℝ) (i : Label b) : 0 ≤ largeCost r i := by
  have hd := offD_nonneg i
  have hw := wOutside_nonneg r i
  unfold largeCost
  positivity

theorem Layer.large (hs : Layer t s) (hb : 0 < b) (hr : 0 < r) (ht : 0 ≤ t)
    (hz : 2*r/b ≤ z.re) (hw : ‖w‖ = 1) (he : CoreMean s t w ((-z) • w)) :
    s.E (residual t w ((-z) • w)) ≤
      s.E (largeCost r) + 12 * Real.sqrt b * s.E (errorWeight t) := by
  have h := hs.from_off hb (by rw [hw]; norm_num) he (large_point hb hr ht hz hw)
    (fun i => by have := sqTail_nonneg r i.high; positivity)
  have hx (i : Label b) : (1-i.χ)*(9*‖i.D‖^2 + 9/b^2 * sqTail r i.high) =
      largeCost r i := by
    unfold largeCost offD wOutside
    ring
  simp only [hx] at h
  exact h

theorem Control.largeCost_le (h : Control t β s) (hr : 0 < r) (hr' : r ≤ 1) :
    s.E (largeCost r) ≤ 10^25 * (Real.sqrt b / r^10) := by
  have hb := h.hb
  have hw := mul_le_mul_of_nonneg_left (h.w_high hr hr') (by positivity : 0 ≤ 9/b^2)
  rw [show 9/b^2*(10^23*(b^2/r^10)*Real.sqrt b) =
      9*10^23 * (Real.sqrt b/r^10) by field_simp] at hw
  have hy : Real.sqrt b ≤ Real.sqrt b/r^10 := (le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right (Real.sqrt_nonneg b) (pow_le_one₀ hr.le hr'))
  unfold largeCost
  rw [E_add, E_mul, E_mul]
  linarith only [h.offD_le, hw, hy, Real.sqrt_nonneg b]

end Milton.P4
