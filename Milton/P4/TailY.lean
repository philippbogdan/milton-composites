import Milton.P4.Tail
import Milton.P4.Projection

/-!
To terminate all scale sums it suffices to cut at core mean norm
64 / b². With this choice the tail costs O(√b).
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β : ℝ} {s : Sample (Label b)}

def tailScale (b : ℝ) : ℝ := 64 / b^2

theorem tailScale_pos (hb : 0 < b) : 0 < tailScale b := by unfold tailScale; positivity

theorem tailScale_ge (hb : 0 < b) (hb' : b ≤ 1) : 64 ≤ tailScale b := by
  rw [tailScale, le_div_iff₀ (by positivity : 0 < b^2)]
  nlinarith

theorem errorWeight_nonneg (hb : 0 < b) (t : ℝ) (i : Label b) :
    0 ≤ errorWeight t i := by unfold errorWeight; positivity

theorem offWeight_nonneg (i : Label b) : 0 ≤ offWeight i := by
  have := offD_nonneg i
  unfold offWeight
  positivity

theorem y_bound (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i : Label b) :
    ‖Y t i‖ ≤ 1 + b⁻¹ * ‖i.W‖ + ‖i.D‖ := by
  unfold Y
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
    abs_of_pos (inv_pos.mpr hb)]
  linarith [mul_le_mul_of_nonneg_left unit_norm_le ht]

theorem tail_algebra (hb : 0 < b) (hb' : b ≤ 1) {H : ℝ} (hH : H = tailScale b)
    (x y : ℝ) :
    3 * (H * (1+b⁻¹*x+y)) - H^2 ≤
      9*y^2 + (9/b^2) * sqTail (2*b⁻¹) x := by
  have h₁ : H = 64*b⁻¹^2 := by rw [hH, tailScale, div_eq_mul_inv, inv_pow]
  have h₂ : 64 ≤ H := hH.symm ▸ tailScale_ge hb hb'
  have h₃ : 0 ≤ H := by linarith
  have h₄ := sq_nonneg (H - 6*y)
  rcases lt_or_ge x (2*b⁻¹) with hx|hx
  · rw [sqTail_zero hx]
    have hw : b⁻¹*x ≤ H/32 := by nlinarith [mul_le_mul_of_nonneg_left hx.le (inv_pos.mpr hb).le]
    linarith [mul_le_mul_of_nonneg_left hw h₃, mul_le_mul_of_nonneg_left h₂ h₃]
  rw [sqTail_sq hx, div_eq_mul_inv, ← inv_pow]
  linarith [sq_nonneg (H-6*b⁻¹*x), mul_le_mul_of_nonneg_left h₂ h₃]

theorem tail_ip (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {M : CMat} (hM : ‖M‖ = tailScale b) (i : Label b) :
    (ip M (act (Y t i) 1 - M)).re ≤
      9*‖i.D‖^2 + (9/b^2)*sqTail (2*b⁻¹) ‖i.W‖ := by
  rw [ip_sub, Complex.sub_re, ip_self_re]
  apply le_trans _ (tail_algebra hb hb' hM _ _)
  apply sub_le_sub_right
  refine ((le_abs_self _).trans (ip_abs _ _)).trans ?_
  rw [act_norm_one]
  have hy := y_bound hb ht ht' i
  gcongr

def yCharge (t : ℝ) (i : Label b) : ℝ :=
  4 * (9*offD i + (9/b^2)*sqTail (2*b⁻¹) ‖i.W‖ + 12 * Real.sqrt b * errorWeight t i)

def yTail (t : ℝ) (i : Label b) : ℝ :=
  i.χ * sqTail (2*tailScale b) ‖Y t i‖

theorem yCharge_nonneg (hb : 0 < b) (t : ℝ) (i : Label b) : 0 ≤ yCharge t i := by
  have h₁ := offD_nonneg i
  have h₂ := sqTail_nonneg (2*b⁻¹) ‖i.W‖
  have h₃ := errorWeight_nonneg hb t i
  unfold yCharge
  positivity

theorem Layer.y_tail (hs : Layer t s) (hb : 0 < b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (he : ‖s.E (coreA t)‖ = tailScale b * s.E χ) :
    s.E (yTail t) ≤ s.E (yCharge t) := by
  have hv := hs.laws.valid
  rcases hv.Eχ.eq_or_lt with hp|hp
  · unfold yTail
    rw [hv.core_absent hp.symm]
    exact hv.nonneg (yCharge_nonneg hb t)
  let M := (s.E χ)⁻¹ • cpx (s.E (coreA t))
  have hM : ‖M‖ = tailScale b := by
    dsimp [M]
    rw [norm_smul, norm_cpx, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), he,
      mul_comm (tailScale b), inv_mul_cancel_left₀ hp.ne']
  have hmean : CoreMean s t 1 M := by
    unfold CoreMean M act
    rw [mul_one, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hr := hs.from_off hb cunit_norm_le hmean (tail_ip hb hb' ht ht' hM)
    (fun i => by have := sqTail_nonneg (2*b⁻¹) ‖i.W‖; positivity)
  have hle (i : Label b) : yTail t i ≤ 4 * residual t 1 M i := by
    have ha := sqTail_shift hM.le (act (Y t i) 1)
    rw [act_norm_one] at ha
    rw [yTail, residual, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha i.χ_nonneg
  refine (hv.mono hle).trans ?_
  unfold yCharge
  rw [E_mul, E_mul, E_add, E_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hr.trans
  apply add_le_add_left
  apply hv.mono
  intro i
  rw [mul_add, mul_left_comm _ 9, ← offD]
  exact add_le_add le_rfl (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (sqTail_nonneg _ _)) (sub_le_self _ i.χ_nonneg))

theorem Control.core_start (h : Control t β s) :
    ‖s.E (coreA t)‖ < tailScale b * s.E χ := by
  have hu := h.valid.norm_sq_E_le (coreA t)
  simp only [coreA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ_nonneg _), mul_pow, χ_sq] at hu
  have hx : ‖s.E (coreA t)‖^2 ≤ 4 := hu.trans h.coreU_le
  rw [h.frac]
  nlinarith [mul_le_mul_of_nonneg_right (tailScale_ge h.hb h.ble.le) h.fpos.le, h.hb']

theorem Control.y_charge (h : Control t β s) :
    s.E (yCharge t) ≤ 800 * Real.sqrt b := by
  unfold yCharge
  rw [E_mul, E_add, E_add, E_mul, E_mul, E_mul]
  have hb := h.hb
  have hw := h.w_tail (inv_pos.mpr hb)
  have ht := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 9/b^2)
  rw [show 9 / b ^ 2 * (4 / b⁻¹ ^ 2 * ((1-b)*b)) = 36 * ((1-b)*b) by field_simp; ring] at ht
  linarith [h.offD_le, h.b_le_sqrt, sq_nonneg b, Real.sqrt_nonneg b,
    mul_le_mul_of_nonneg_left h.errorWeight_le (Real.sqrt_nonneg b)]

theorem Control.y_tail (h : Control t β s) :
    s.E (yTail t) ≤ 800 * Real.sqrt b := by
  let f := fun q : ℝ × Mat => ‖q.2‖ - tailScale b * q.1
  have hf : Continuous f := by unfold f; fun_prop
  apply le_trans _ h.y_charge
  apply Sample.cut_le (data := fun i => (i.χ, coreA t i)) (Layer.hereditary t)
    (passage_lt hf 0) _ _ h.layer
  · rw [E_pair]
    exact sub_neg.mpr h.core_start
  · intro i _ hi
    have hu : yTail t i = 0 := by
      rw [yTail]
      by_cases hc : i.χ = 0
      · rw [hc, zero_mul]
      have hc' : i.χ = 1 := by unfold χ at *; split at hc <;> simp_all
      change ‖coreA t i‖ - tailScale b * i.χ < 0 at hi
      rw [coreA, hc', one_smul, mul_one] at hi
      rw [sqTail_zero (by linarith [tailScale_pos h.hb] : ‖Y t i‖ < 2*tailScale b), mul_zero]
    rw [hu]
    exact yCharge_nonneg h.hb _ _
  · intro u hu he
    rw [E_pair] at he
    exact hu.y_tail h.hb h.ble.le h.htpos.le h.ht'.le (sub_eq_zero.mp he)

end Milton.P4
