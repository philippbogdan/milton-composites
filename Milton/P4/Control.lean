import Milton.P4.Budget

/-!
Consequences of a bounded score and a matching weak reading.
The constants here are absolute and do not depend on t or the depth.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius

variable {b t β : ℝ} {s : Sample (Label b)}

structure Control (t β : ℝ) (s : Sample (Label b)) : Prop extends Balanced t s where
  hb : 0 < b
  hb' : b ≤ 1/2
  ht : 1/3 < t
  ht' : t < 1/2
  score_le : β ≤ 1
  budget : dCost s ≤ (1-b) * β
  moment_le : t + β - 2*Real.sqrt b ≤ moment s

def errorWeight (t : ℝ) (i : Label b) : ℝ := b * ‖Y t i‖^2 + ‖i.D‖^2
def offWeight (i : Label b) : ℝ := ‖i.W‖^2 + b^2*‖i.D‖^2 + offD i
def badArea (t : ℝ) (i : Label b) : ℝ := i.χ * max 0 (-area (Y t i))

theorem badArea_nonneg (t : ℝ) (i : Label b) : 0 ≤ badArea t i :=
  mul_nonneg i.χ_nonneg (le_max_left _ _)

theorem dCost_nonneg (h : s.Valid) : 0 ≤ dCost s := h.nonneg fun _ => sq_nonneg _

namespace Control
variable (h : Control t β s)
include h

theorem fpos : 0 < 1-b := by linarith [h.hb']

theorem htpos : 0 < t := by linarith [h.ht]

theorem ble : b < 1 := by linarith [h.hb']

theorem sqrt_le : Real.sqrt b ≤ 1 := by
  nlinarith [Real.sq_sqrt h.hb.le, h.hb']

theorem b_le_sqrt : b ≤ Real.sqrt b := by
  nlinarith [Real.sq_sqrt h.hb.le, Real.sqrt_nonneg b, h.sqrt_le]

theorem score_nonneg : 0 ≤ β :=
  nonneg_of_mul_nonneg_right ((dCost_nonneg h.valid).trans h.budget) h.fpos

theorem d_le : dCost s ≤ β := by
  linarith [h.budget, mul_nonneg h.hb.le h.score_nonneg]

theorem d_one : dCost s ≤ 1 := h.d_le.trans h.score_le

theorem cross_le : |cross s| ≤ Real.sqrt b := by
  have hx := h.valid.cauchy (fun i => ‖i.D‖) (fun i => ‖i.W‖)
  rw [h.w_norm] at hx
  have he : |cross s| ≤ s.E (fun i => ‖i.D‖ * ‖i.W‖) := by
    rw [← Real.norm_eq_abs]
    refine (h.valid.norm_E_le (fun i => dot i.D i.W)).trans ?_
    apply h.valid.mono
    intro i
    rw [Real.norm_eq_abs]
    exact abs_dot _ _
  apply he.trans
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h.hb.le]
  refine hx.trans ?_
  change dCost s * ((1-b)*b) ≤ b
  linarith [mul_le_mul_of_nonneg_right h.d_one (mul_nonneg h.fpos.le h.hb.le), sq_nonneg b]

theorem cross_upper : cross s ≤ Real.sqrt b := (le_abs_self _).trans h.cross_le

theorem cross_lower : -Real.sqrt b ≤ cross s := (abs_le.mp h.cross_le).1

theorem offD_le : s.E offD ≤ 6*Real.sqrt b := by
  have hm := h.moment_le
  rw [h.weak_moment h.hb] at hm
  have h₁ := mul_le_mul_of_nonneg_left h.cross_upper (show 0 ≤ 1+t by linarith [h.ht])
  have h₂ := mul_le_mul_of_nonneg_right h.ht'.le (Real.sqrt_nonneg b)
  linarith [h.d_le, mul_le_mul_of_nonneg_left h.d_one h.hb.le, h.b_le_sqrt,
    mul_nonneg h.hb.le h.htpos.le, Real.sqrt_nonneg b]

theorem offWeight_le : s.E offWeight ≤ 8*Real.sqrt b := by
  unfold offWeight
  rw [E_add, E_add, E_mul, h.w_norm]
  change (1-b)*b + b^2*dCost s + s.E offD ≤ _
  linarith [h.offD_le, mul_le_mul_of_nonneg_left h.d_one (sq_nonneg b), h.b_le_sqrt, Real.sqrt_nonneg b]

theorem errorWeight_le : s.E (errorWeight t) ≤ 8 := by
  unfold errorWeight
  rw [E_add, E_mul]
  change _ + dCost s ≤ _
  have ht2 : t^2 ≤ 1 := by nlinarith [h.ht, h.ht']
  have hbt2 := mul_le_mul_of_nonneg_left ht2 h.hb.le
  linarith [h.y_variance h.hb, h.cross_lower, h.sqrt_le, h.d_one,
    mul_le_mul_of_nonneg_left h.d_one h.hb.le, h.hb']

theorem coreU_le : coreU t s ≤ 4 := by
  rw [h.core_energy h.hb, h.core_trace h.hb]
  have hf : (1-b)*(3*t-1)+cross s ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left h.ht'.le h.fpos.le, h.cross_upper,
      h.sqrt_le, h.hb]
  linarith [mul_le_mul_of_nonneg_left hf h.htpos.le, h.ht', h.cross_upper,
    h.sqrt_le, mul_nonneg h.hb.le (dCost_nonneg h.valid)]

theorem floor_le :
    floorValue t ≤ β + 8*Real.sqrt b + 4*s.E (badArea t) := by
  have ha : -(s.E (badArea t)) ≤ s.E (fun i => i.χ * area (Y t i)) := by
    rw [← E_neg]
    apply h.valid.mono
    intro i
    unfold badArea
    linarith [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-area (Y t i))) i.χ_nonneg]
  have hk : (3-5*t) * cross s ≥ -2*Real.sqrt b := by
    have hpos : 0 ≤ 3-5*t := by linarith [h.ht']
    linarith [mul_le_mul_of_nonneg_left h.cross_lower hpos,
      mul_le_mul_of_nonneg_right h.ht.le (Real.sqrt_nonneg b), Real.sqrt_nonneg b]
  have hc : 0 ≤ s.E (badArea t) := h.valid.nonneg (badArea_nonneg t)
  have hi : 0 ≤ 4*Real.sqrt b + 2*s.E (badArea t) := by positivity
  apply le_of_mul_le_mul_left _ h.fpos
  linarith [h.area_cost h.hb, h.budget, mul_le_mul_of_nonneg_left h.d_one h.hb.le,
    h.b_le_sqrt, mul_le_mul_of_nonneg_right h.hb' hi, Real.sqrt_nonneg b]

end Control
end Milton.P4
