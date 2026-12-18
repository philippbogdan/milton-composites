import Milton.P4.Budget

/-!
A trial at twice the increment bounds the field defect. A further
small-increment trial bounds the third moment in the needed direction.
-/
noncomputable section
namespace Milton.P4
open Matrix Label Sample
open scoped Matrix.Norms.Frobenius

variable {b t : ℝ} {s : Sample (Label b)}

def highEnergy (t c : ℝ) (x : Label b) : ℝ :=
  (1 + c/b * x.χ) * ‖(1:Mat) + c • Y t x‖^2

def lowEnergy (h : ℝ) (x : Label b) : ℝ :=
  (1 + h * x.χ) * ‖(1:Mat) - h • x.W‖^2

theorem Balanced.high_energy (h : Balanced t s) (c : ℝ) :
    s.E (highEnergy t c) =
      3 + 2*c*(3*t) + c^2*s.E (fun i => ‖Y t i‖^2) +
        c/b * (3*(1-b) + 2*c*coreT t s + c^2*coreU t s) := by
  have hx (i : Label b) :
      highEnergy t c i =
        3 + 2*c*(Y t i).trace + c^2 * ‖Y t i‖^2 +
          c/b * (3*i.χ + 2*c*(i.χ * (Y t i).trace) + c^2 * (i.χ * ‖Y t i‖^2)) := by
    rw [highEnergy, mnorm_add, one_dot, mnorm_smul, trace_smul, smul_eq_mul, unit_norm]
    ring
  have hy : s.E (fun i => (Y t i).trace) = 3*t := by
    rw [E_trace, h.y, trace_smul, smul_eq_mul]
    norm_num [mul_comm]
  rw [funext hx]
  simp only [E_add, E_mul, E_const, h.frac, hy, coreT, coreU]

theorem Balanced.low_energy (h : Balanced t s) (hb : 0 < b) (a : ℝ) :
    s.E (lowEnergy a) = 3 + 3*a*(1-b) - (1-b)*b*a^2 + b^2*a^3*moment s := by
  have hx (i : Label b) :
      lowEnergy a i =
        3 - 2*a*i.W.trace + a^2 * ‖i.W‖^2 + (3*a-2*a^2*b)*i.χ +
          a^3 * (i.χ * ‖i.W‖^2) := by
    rw [lowEnergy, mnorm_sub, one_dot, mnorm_smul, trace_smul, smul_eq_mul, unit_norm]
    linear_combination -2*a^2 * i.χ_mul_trace
  rw [funext hx]
  simp only [E_add, E_sub, E_mul, E_const, h.frac, h.w_norm, E_trace, h.w, trace_zero, moment]
  field_simp
  ring

theorem Balanced.weak_le_moment (h : Balanced t s) (hb : 0 < b) {K : Ratio → ℝ}
    (htest : 3 * K (low b hb) ≤ s.E (lowEnergy (b^4))) :
    weak b hb K ≤ moment s := by
  rw [h.low_energy hb] at htest
  rw [weak, div_le_iff₀ (by positivity)]
  linarith

theorem Balanced.score_budget (h : Balanced t s) (hb : 0 < b) (h1 : b < 1)
    {s₁ s₂ : ℝ}
    (hfirst : 3 * (1+t)^2 * s₁ = s.E (highEnergy t 1))
    (hsecond : 3 * (1+2*t)^2 * s₂ ≤ s.E (highEnergy t 2)) :
    dCost s ≤ (1-b) * score b t s₁ s₂ := by
  rw [h.high_energy, h.core_trace hb] at hfirst hsecond
  have hf : 0 < 1-b := by linarith
  have h₂ := mul_le_mul_of_nonneg_left hsecond hb.le
  have h₁ := congrArg (b * ·) hfirst
  have he : b * ((1-b)*score b t s₁ s₂) =
      (1-b) * (1 - 6*(1+t)^2 + 3/2*(1+2*t)^2) +
      6*(1+t)^2 * (s₁-1)*b - 3/4*(1+2*t)^2 * (s₂-1)*b := by
    unfold score
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hb
  rw [he]
  field_simp at h₁ h₂
  linarith [h.y_variance hb]

end Milton.P4
