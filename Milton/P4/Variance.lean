import Milton.P4.WorkC
import Milton.P4.Control

/-!
The key conditional variance identity. A prescribed matrix M may be a
single eigenvalue on a complex probe, or the whole normalized core mean.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {b t β : ℝ} {s : Sample (Label b)}

theorem rsmul_re (r : ℝ) (z : ℂ) : (r • z).re = r*z.re := by simp

theorem rsmul_im (r : ℝ) (z : ℂ) : (r • z).im = r*z.im := by simp

/-- Action on complex probes with real input matrices. -/
def act (A : Mat) (w : CMat) : CMat := cpx A * w

theorem act_add (A B : Mat) (w : CMat) : act (A+B) w = act A w + act B w := by
  simp only [act, map_add, add_mul]

theorem act_sub (A B : Mat) (w : CMat) : act (A-B) w = act A w - act B w := by
  simp only [act, map_sub, sub_mul]

theorem act_smul (a : ℝ) (A : Mat) (w : CMat) : act (a • A) w = a • act A w := by
  simp only [act, cpx_smul_real, Matrix.smul_mul]

@[simp] theorem act_one (w : CMat) : act 1 w = w := by simp [act]

theorem act_norm (A : Mat) (w : CMat) : ‖act A w‖ ≤ ‖A‖ * ‖w‖ := by
  simpa only [norm_cpx, act] using frobenius_norm_mul (cpx A) w

@[simp] theorem act_norm_one (A : Mat) : ‖act A 1‖ = ‖A‖ := by simp [act]

theorem Sample.E_act {α : Type} (s : Sample α) (A : α → Mat) (w : CMat) :
    s.E (fun i => act (A i) w) = act (s.E A) w := by
  unfold act
  rw [E_cmulMat_r, E_cpx]

def coreA (t : ℝ) (i : Label b) := i.χ • Y t i

def residual (t : ℝ) (w M : CMat) (i : Label b) : ℝ :=
  i.χ * ‖act (Y t i) w - M‖^2

theorem residual_nonneg (t : ℝ) (w M : CMat) (i : Label b) :
    0 ≤ residual t w M i := mul_nonneg i.χ_nonneg (sq_nonneg _)

def CoreMean (s : Sample (Label b)) (t : ℝ) (w M : CMat) : Prop :=
  act (s.E (coreA t)) w = s.E χ • M

variable {w M : CMat}

theorem CoreMean.probe (he : CoreMean s t w M) :
    s.E (fun i => (ip M (act (coreA t i) w)).re) = s.E χ * ‖M‖^2 := by
  rw [E_re, E_ip, E_act, he, ip_smul_real, rsmul_re, ip_self_re]

theorem CoreMean.variance (he : CoreMean s t w M) :
    s.E (residual t w M) =
      s.E (fun i => i.χ * ‖act (Y t i) w‖^2) - s.E χ * ‖M‖^2 := by
  have hx (i : Label b) :
      residual t w M i = i.χ * ‖act (Y t i) w‖^2 -
        2*(ip M (act (coreA t i) w)).re + i.χ * ‖M‖^2 := by
    rw [residual, csub_norm, ip_re_comm, coreA, act_smul, ip_smul_real, rsmul_re]
    ring
  rw [funext hx, E_add, E_sub, E_mul _ 2, he.probe, E_mul_right]
  ring

theorem Layer.probe_work (hs : Layer t s) (w : CMat) :
    s.E (fun i => i.χ * ‖act (Y t i) w‖^2) +
      b * s.E (fun i => (ip (act (Y t i) w) (act i.D w)).re) =
      (ip (act (s.E (Y t)) w) (act (s.E (coreA t)) w)).re +
      b * (ip (act (s.E (Y t)) w) (act (s.E D) w)).re := by
  have h := hs.yj.probe w
  change s.E (fun i => ip (act (Y t i) w) (act (J t i) w)) =
    ip (act (s.E (Y t)) w) (act (s.E (J t)) w) at h
  have he := congrArg Complex.re h
  rw [← E_re, E_J] at he
  simp only [J, act_add, act_smul, ip_add, ip_smul_real, Complex.add_re, rsmul_re,
    ip_self_re, E_add, E_mul] at he
  exact he

theorem weighted_ip_le (hb : 0 < b) (hw : ‖w‖ ≤ 2) (X Y : Mat) :
    |b * (ip (act X w) (act Y w)).re| ≤
    6 * Real.sqrt b * (b*‖X‖^2 + ‖Y‖^2) := by
  have hx : ‖act X w‖ ≤ ‖X‖ * 2 := (act_norm X w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hy : ‖act Y w‖ ≤ ‖Y‖ * 2 := (act_norm Y w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [abs_mul, abs_of_pos hb]
  have h := mul_le_mul hx hy (norm_nonneg _) (by positivity)
  have hi := (ip_abs (act X w) (act Y w)).trans
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 3 by norm_num))
  have hsq := sq_nonneg (Real.sqrt b * ‖X‖ - ‖Y‖)
  rw [sub_sq, mul_pow, Real.sq_sqrt hb.le] at hsq
  have hn := mul_nonneg (Real.sqrt_nonneg b) hsq
  rw [mul_add, mul_sub, show Real.sqrt b * (2 * (Real.sqrt b * ‖X‖) * ‖Y‖) =
      2 * b * ‖X‖ * ‖Y‖ by
        linear_combination 2 * ‖X‖ * ‖Y‖ * Real.sq_sqrt hb.le] at hn
  linarith [mul_le_mul_of_nonneg_left hi hb.le]

theorem Layer.variance (hs : Layer t s) (hb : 0 < b) (hw : ‖w‖ ≤ 2)
    (he : CoreMean s t w M) :
    s.E (residual t w M) ≤
      (ip M (s.E χ • (act (s.E (Y t)) w - M))).re +
      12 * Real.sqrt b * s.E (errorWeight t) := by
  have h := hs.probe_work w
  rw [he, ip_re_comm, smul_ip_real, rsmul_re] at h
  rw [he.variance, ip_smul_real, rsmul_re, ip_sub, Complex.sub_re, ip_self_re]
  have hv := hs.laws.valid
  have hx := (abs_le.mp (weighted_ip_le hb hw (s.E (Y t)) (s.E D))).2
  have hy : b * ‖s.E (Y t)‖^2 + ‖s.E D‖^2 ≤ s.E (errorWeight t) := by
    unfold errorWeight
    rw [E_add, E_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv.norm_sq_E_le _) hb.le) (hv.norm_sq_E_le _)
  have hu := hx.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hl : s.E (fun i => -(6 * Real.sqrt b) * errorWeight t i) ≤
      s.E (fun i => b * (ip (act (Y t i) w) (act i.D w)).re) := by
    apply hv.mono
    intro i
    rw [neg_mul]
    exact (abs_le.mp (weighted_ip_le hb hw (Y t i) i.D)).1
  rw [E_mul, E_mul] at hl
  linarith

end Milton.P4
