import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Restoring two moments of a masked curvature on an interval. After
normalizing the interval to [0,1], the Gram matrix of 1 and x changes
little when the mask omits little mass. A small affine correction before
masking restores the value and slope of the primitive at the right end.
-/
noncomputable section
namespace Milton.P11.Profile

open MeasureTheory
open scoped ContDiff

variable {a b δ : ℝ}

private theorem coefficient_bound {A B x y L D : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hD : L^2/20 ≤ D)
    (hA : |A| ≤ 2*L) (hB : |B| ≤ 2*L) (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    |(A*x - B*y) / D| ≤ 100*δ / L := by
  have hD' : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hn : |A*x - B*y| ≤ 2*L*δ + 2*L*δ := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hA hx (abs_nonneg _) (by positivity))
      (mul_le_mul hB hy (abs_nonneg _) (by positivity))
  rw [abs_div, abs_of_pos hD', div_le_div_iff₀ hD' hL]
  exact (mul_le_mul_of_nonneg_right hn hL.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hD hδ, mul_nonneg hδ (sq_nonneg L)])

/-- Uniformly small coefficients for the two moment equations. -/
theorem coefficients {A B C x y L : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hsmall : δ ≤ L/1000)
    (hA : |L - A| ≤ δ) (hB : |L/2 - B| ≤ δ) (hC : |L/3 - C| ≤ δ)
    (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    ∃ c d : ℝ, A*c+B*d = x ∧ B*c+C*d = y ∧ |c| + |d| ≤ 200*δ / L := by
  rw [abs_le] at hA hB hC
  have h₁ : 99/100*L ≤ A := by linarith
  have h₂ : |B| ≤ 51/100*L := by rw [abs_le]; constructor <;> linarith
  have h₃ : 32/100*L ≤ C := by linarith
  have hdet : L^2/20 ≤ A*C-B^2 := by
    have hh := mul_le_mul h₁ h₃ (by positivity) (by linarith)
    have hb := (sq_le_sq₀ (abs_nonneg B) (by positivity)).mpr h₂
    rw [sq_abs] at hb
    linarith only [hh,hb,sq_nonneg L]
  have hd : 0 < A*C-B^2 := lt_of_lt_of_le (by positivity) hdet
  have ha : |A| ≤ 2*L := by rw [abs_le]; constructor <;> linarith
  have hb : |B| ≤ 2*L := by linarith
  have hc : |C| ≤ 2*L := by rw [abs_le]; constructor <;> linarith
  refine ⟨(C*x-B*y)/(A*C-B^2), (A*y-B*x)/(A*C-B^2), ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd.ne']
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd.ne']
    ring
  · exact (add_le_add (coefficient_bound hL hδ hdet hc hb hx hy)
      (coefficient_bound hL hδ hdet ha hb hy hx)).trans (le_of_eq (by ring))

def u (a b t : ℝ) : ℝ := (t-a)/(b-a)

theorem smooth_u (a b : ℝ) : ContDiff ℝ ∞ (u a b) := by
  unfold u
  exact (contDiff_id.sub contDiff_const).div_const _

theorem u_mem (h : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    u a b t ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right ht.2 a)⟩

theorem u_integral (h : a < b) :
    (∫ t in a..b, u a b t) = (b-a)/2 := by
  unfold u
  have hi : Continuous (fun t : ℝ => t) := continuous_id
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (hi.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have hd := sub_pos.mpr h
  field_simp
  ring

theorem u_sq_integral (h : a < b) :
    (∫ t in a..b, (u a b t)^2) = (b-a)/3 := by
  have hq : (fun t => (u a b t)^2) = fun t => (t^2 - (2*a)*t + a^2) / (b-a)^2 := by
    funext t
    unfold u
    rw [div_pow]
    congr 1
    ring
  have h₁ : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
  have h₂ : Continuous (fun t : ℝ => 2*a*t) := continuous_const.mul continuous_id
  have h₃ : Continuous (fun t : ℝ => t^2 - 2*a*t) := h₁.sub h₂
  rw [hq, intervalIntegral.integral_div, intervalIntegral.integral_add
    (h₃.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  have hd := sub_pos.mpr h
  norm_num
  field_simp
  ring

theorem lost {p f : ℝ → ℝ} (h : a < b) (hp : Continuous p)
    (hp' : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1) (hm : (∫ t in a..b, 1 - p t) ≤ δ)
    (hf : Continuous f) (hf' : ∀ t ∈ Set.Icc a b, |f t| ≤ 1) :
    |(∫ t in a..b, f t) - (∫ t in a..b, p t * f t)| ≤ δ := by
  have hpf : Continuous (fun t => p t * f t) := hp.mul hf
  have hdiff : Continuous (fun t => |f t - p t * f t|) := (hf.sub hpf).abs
  have hp1 : Continuous (fun t => 1 - p t) := continuous_const.sub hp
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hpf.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs h.le).trans
  refine le_trans ?_ hm
  apply intervalIntegral.integral_mono_on h.le
    (hdiff.intervalIntegrable _ _) (hp1.intervalIntegrable _ _)
  intro t ht
  have hn := sub_nonneg.mpr (hp' t).2
  rw [← one_sub_mul, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hf' _ ht)

end Milton.P11.Profile
