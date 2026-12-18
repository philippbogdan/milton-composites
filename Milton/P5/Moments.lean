import Milton.P5.Directions
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Positivity

/-!
The data attached to a law carry the product topology of their individual
real coordinates. The bounds are uniform over geometry. In particular
the mixed moment is a continuous bilinear form in the symbol arguments,
even for data obtained by taking pointwise limits of mixtures.
-/

noncomputable section
namespace Milton.P5

abbrev Moments := ℝ × (Symb → ℝ) × (Symb → Symb → ℝ)

abbrev frac (D : Moments) : ℝ := D.1
abbrev μ (D : Moments) : Symb → ℝ := D.2.1
abbrev K (D : Moments) : Symb → Symb → ℝ := D.2.2

structure Regular (D : Moments) : Prop where
  frac_low : 0 ≤ frac D
  frac_high : frac D ≤ 1
  mass : μ D 1 ≤ 1
  mono : ∀ a b : Symb, (∀ n, a n ≤ b n) → μ D a ≤ μ D b
  add : ∀ a b : Symb, μ D (a+b) = μ D a + μ D b
  smul : ∀ (c : ℝ) (a : Symb), μ D (c • a) = c * μ D a
  symm : ∀ a b : Symb, K D a b = K D b a
  pair_add : ∀ a b c : Symb, K D (a+b) c = K D a c + K D b c
  pair_smul : ∀ (c : ℝ) (a b : Symb), K D (c • a) b = c * K D a b
  pos : ∀ a : Symb, 0 ≤ K D a a
  dom : ∀ a : Symb, K D a a ≤ μ D (a*a)

def residual (D : Moments) (p r : Symb) : ℝ :=
  9 + 27*frac D + 175*μ D p + 5175*μ D r + 7500*K D p r

def Obstruct (D : Moments) : Prop :=
  ∀ p r, (∀ n : Dir, 0 ≤ p n ∧ 0 ≤ r n ∧ p n+r n ≤ 1) →
    1/225 ≤ residual D p r

namespace Regular
variable {D : Moments} (h : Regular D)
include h

theorem zero : μ D 0 = 0 := by simpa using h.smul 0 0

theorem nonneg (a : Symb) (ha : ∀ n, 0 ≤ a n) : 0 ≤ μ D a := by
  rw [← h.zero]
  exact h.mono _ _ ha

theorem pair_zero (a : Symb) : K D 0 a = 0 := by simpa using h.pair_smul 0 0 a

theorem pair_add_right (a b c : Symb) :
    K D a (b+c) = K D a b + K D a c := by
  rw [h.symm a, h.pair_add, h.symm b, h.symm c]

theorem pair_smul_right (c : ℝ) (a b : Symb) :
    K D a (c • b) = c * K D a b := by
  rw [h.symm a, h.pair_smul, h.symm b]

theorem mu_bound (a : Symb) : |μ D a| ≤ ‖a‖ := by
  have hh (n : Dir) : -‖a‖ ≤ a n ∧ a n ≤ ‖a‖ :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using a.norm_coe_le_norm n)
  have h₁ := h.mono ((-‖a‖) • 1) a (fun n => by simpa using (hh n).1)
  have h₂ := h.mono a (‖a‖ • 1) (fun n => by simpa using (hh n).2)
  rw [h.smul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h.mass (norm_nonneg a)]

theorem diag_bound (a : Symb) : K D a a ≤ ‖a‖ ^ 2 := by
  rw [pow_two]
  exact (h.dom a).trans (((le_abs_self _).trans (h.mu_bound _)).trans (norm_mul_le a a))

theorem pair_bound (a b : Symb) : |K D a b| ≤ ‖a‖ * ‖b‖ := by
  by_cases ha : a = 0
  · rw [ha,h.pair_zero]
    simp
  by_cases hb : b = 0
  · rw [hb,h.symm,h.pair_zero]
    simp
  have hp : 0 < 2 * ‖a‖ * ‖b‖ :=
    mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr ha)) (norm_pos_iff.mpr hb)
  have h₁ := h.pos (‖b‖ • a + ‖a‖ • b)
  have h₂ := h.pos (‖b‖ • a + (-‖a‖) • b)
  simp only [h.pair_add, h.pair_add_right, h.pair_smul, h.pair_smul_right,
    h.symm b a] at h₁ h₂
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (h.diag_bound a) (sq_nonneg ‖b‖),
      mul_le_mul_of_nonneg_left (h.diag_bound b) (sq_nonneg ‖a‖)]

def linear : Symb →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := μ D
       map_add' := h.add
       map_smul' := h.smul } : Symb →ₗ[ℝ] ℝ) 1 (fun a => by
        change ‖μ D a‖ ≤ 1 * ‖a‖
        rw [one_mul, Real.norm_eq_abs]
        exact h.mu_bound a)

def bilinear : Symb →L[ℝ] Symb →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (K D) h.pair_add h.pair_smul h.pair_add_right
    h.pair_smul_right).mkContinuous₂ 1 (fun a b => by
      change ‖K D a b‖ ≤ 1 * ‖a‖ * ‖b‖
      rw [one_mul, Real.norm_eq_abs]
      exact h.pair_bound a b)

end Regular
end Milton.P5
