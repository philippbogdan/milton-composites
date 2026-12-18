import Milton.P4.Laminate
import Milton.P4.Score
import Mathlib.Tactic.FieldSimp

/-!
The work identities at the root and the cost of a negative area.
These computations avoid spectral representations of the entire tree.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius

variable {b t : ℝ}

def dCost (s : Sample (Label b)) : ℝ := s.E (fun i => ‖i.D‖^2)
def cross (s : Sample (Label b)) : ℝ := s.E (fun i => dot i.D i.W)
def coreT (t : ℝ) (s : Sample (Label b)) : ℝ := s.E (fun i => i.χ * (Y t i).trace)
def coreU (t : ℝ) (s : Sample (Label b)) : ℝ := s.E (fun i => i.χ * ‖Y t i‖^2)
def moment (s : Sample (Label b)) : ℝ := s.E (fun i => i.χ * ‖i.W‖^2) / b^2
def offD (i : Label b) : ℝ := (1-i.χ) * ‖i.D‖^2

theorem offD_nonneg (i : Label b) : 0 ≤ offD i :=
  mul_nonneg (sub_nonneg.mpr i.χ_le) (sq_nonneg _)

theorem Label.χ_mul_trace (i : Label b) : i.χ * i.W.trace = b*i.χ := by
  rw [tr_eq]
  linarith [i.χ_sq]

theorem Label.core_Y_trace (hb : 0 < b) (t : ℝ) (i : Label b) :
    i.χ * (Y t i).trace = (3*t-1) * i.χ + i.χ * i.D.trace := by
  have h1 : (1:Mat).trace = 3 := by norm_num
  rw [Y, trace_add, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, h1]
  field_simp
  linarith [i.χ_mul_trace]

namespace Balanced
variable {s : Sample (Label b)} (h : Balanced t s)
include h

theorem d_cross : s.E (fun i => i.χ * i.D.trace) = cross s := by
  have h' := h.layer.laws.dz.dot_eq
  simp only [Z, dot_sub, dot_smul, dot_one, E_sub, h.d, zero_dot] at h'
  exact sub_eq_zero.mp h'

theorem core_trace (hb : 0 < b) :
    coreT t s = (1-b)*(3*t-1) + cross s := by
  simp only [coreT, Label.core_Y_trace hb, E_add, E_mul_right, h.frac, h.d_cross, mul_comm (3*t-1)]

theorem core_dy :
    s.E (fun i => i.χ * dot i.D (Y t i)) = -(b * dCost s) := by
  have h' := h.layer.laws.dj.dot_eq
  simp only [J, dot_add, dot_smul, dot_self, E_add, E_mul, h.d, zero_dot] at h'
  exact eq_neg_of_add_eq_zero_left h'

theorem weight_y :
    s.E (fun i => dot (Y t i) i.D) = dCost s - b⁻¹ * cross s := by
  have hx (i : Label b) :
      dot (Y t i) i.D = t * i.D.trace - b⁻¹ * dot i.D i.W + ‖i.D‖^2 := by
    rw [Y, add_dot, sub_dot, smul_dot, smul_dot, one_dot, dot_comm i.W i.D, dot_self]
  simp only [hx, E_add, E_sub, E_mul, E_trace, h.d, trace_zero, dCost, cross]
  ring

theorem core_energy (hb : 0 < b) :
    coreU t s = t * coreT t s - b * dCost s + cross s := by
  have h' := h.layer.yj.dot_eq
  rw [h.y, h.j, smul_dot, one_dot, ← E_trace] at h'
  have hx (i : Label b) :
      dot (Y t i) (J t i) = i.χ * ‖Y t i‖^2 + b * dot (Y t i) i.D := by
    rw [J, dot_add, dot_smul, dot_smul, dot_self]
  simp only [hx, E_add, E_mul, h.weight_y, trace_smul, smul_eq_mul] at h'
  change coreU t s + b * (dCost s - b⁻¹ * cross s) = t * coreT t s at h'
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at h'
  linarith

theorem y_variance (hb : 0 < b) :
    b * (s.E (fun i => ‖Y t i‖^2) - 3*t^2) = 1-b - 2 * cross s + b*dCost s := by
  have hw := s.variance (Y t)
  rw [h.y, mnorm_smul, unit_norm] at hw
  have hx (i : Label b) :
      ‖Y t i - t • (1:Mat)‖^2 =
        ‖i.D‖^2 - (2*b⁻¹) * dot i.D i.W + (b⁻¹)^2 * ‖i.W‖^2 := by
    have h₁ : Y t i - t • (1:Mat) = i.D - b⁻¹ • i.W := by unfold Y; abel
    rw [h₁, mnorm_sub, dot_smul, mnorm_smul, mul_assoc]
  simp only [hx, E_add, E_sub, E_mul, h.w_norm] at hw
  change dCost s - 2*b⁻¹ * cross s + (b⁻¹)^2 * ((1-b)*b) =
    s.E (fun i => ‖Y t i‖^2) - t^2*3 at hw
  rw [mul_comm 3, ← hw]
  field_simp
  ring

theorem weak_moment (hb : 0 < b) :
    moment s = dCost s - s.E offD + (1-b)*t + (1+t)*cross s + b*dCost s := by
  have hx (i : Label b) :
      (b⁻¹)^2 * (i.χ * ‖i.W‖^2) =
        3*t^2 * i.χ + 2*t * (i.χ * i.D.trace) + ‖i.D‖^2 - offD i -
        2*t * (i.χ * (Y t i).trace) - 2 * (i.χ * dot i.D (Y t i)) +
        i.χ * ‖Y t i‖^2 := by
    have he : b⁻¹ • i.W = t • (1:Mat) + i.D - Y t i := by unfold Y; abel
    rw [← mul_assoc, mul_comm ((b⁻¹)^2), mul_assoc, ← mnorm_smul, he, mnorm_sub,
      mnorm_add, mnorm_smul, unit_norm, add_dot, smul_dot, one_dot, smul_dot, one_dot]
    unfold offD
    ring
  have he := congrArg s.E (funext hx)
  simp only [E_add, E_sub, E_mul, h.frac, h.core_dy, h.d_cross] at he
  change b⁻¹^2 * s.E (fun i => i.χ * ‖i.W‖^2) =
    3*t^2*(1-b) + 2*t*cross s + dCost s - s.E offD - 2*t*coreT t s -
      2*(-(b*dCost s)) + coreU t s at he
  rw [moment, div_eq_mul_inv, mul_comm, ← inv_pow, he, h.core_energy hb, h.core_trace hb]
  ring

theorem area_cost (hb : 0 < b) :
    (1-b) * floorValue t + (3-5*t) * cross s - b*dCost s +
      2*s.E (fun i => i.χ * area (Y t i)) ≤ dCost s := by
  have hx (i : Label b) :
      i.χ * ‖Y t i‖^2 + 2 * (i.χ * area (Y t i)) ≤
        (3*t-1)^2 * i.χ + 2*(3*t-1) * (i.χ * i.D.trace) +
        (‖i.D‖^2 + 2 * area i.D) := by
    rcases show i.χ = 0 ∨ i.χ = 1 from by unfold χ; split <;> simp with hχ|hχ
    · rw [hχ, area_eq]
      simp only [zero_mul, mul_zero, add_zero, zero_add]
      positivity
    · have ht := Label.core_Y_trace hb t i
      rw [hχ, one_mul, one_mul, mul_one] at ht
      have hy : Y t i - (Y t i)ᵀ = i.D - i.Dᵀ := by
        simp only [Y, transpose_add, transpose_sub, transpose_smul, transpose_one, i.symm]
        abel
      rw [hχ, one_mul, one_mul, one_mul, mul_one, area_eq, area_eq, ht, hy]
      exact le_of_eq (by ring)
  have hc := h.valid.mono hx
  simp only [E_add, E_mul, h.frac, h.d_cross, h.layer.laws.minors, h.d, area_zero] at hc
  change coreU t s + 2 * s.E (fun i => i.χ * area (Y t i)) ≤
    (3*t-1)^2 * (1-b) + 2*(3*t-1) * cross s + (dCost s + 2 * 0) at hc
  rw [h.core_energy hb, h.core_trace hb] at hc
  unfold floorValue
  linarith

end Balanced
end Milton.P4
