import Milton.Common.Periodic.Model
import Milton.Common.Isotropic

/-!
Uniform ellipticity and the two conjugate energy densities of the two
isotropic solids. The period measure stays unchanged under any of the
allowed changes of cell coordinates.
-/
noncomputable section
namespace Milton.Bounds
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {a b κ μ h : ℝ}

namespace IsotropicPhase

/-- Stiffness parameterized by its two eigenvalues. -/
def law (d : ℕ) (a b : ℝ) : Tensor d := iso d (a / d) (b / 2)

theorem law_pd (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) : pd (law d a b) :=
  iso_pd d (div_pos ha (by exact_mod_cast hd)) (half_pos hb)

theorem law_apply (a b : ℝ) (F : V d) :
    law d a b F = b • F + ((a-b) * trace F / d) • eye d := by
  rw [law, iso_apply, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf

theorem law_trace (hd : 0 < d) (a b : ℝ) (F : V d) :
    trace (law d a b F) = a * trace F := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [← eye_inner, law_apply, inner_add_right, tensor_inner_smul_right,
    tensor_inner_smul_right, eye_inner, eye_inner, trace_eye]
  field_simp
  ring

theorem law_inv_apply (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (F : V d) :
    law d a⁻¹ b⁻¹ (law d a b F) = F := by
  rw [law_apply, law_trace hd, law_apply, smul_add, smul_smul, inv_mul_cancel₀ hb.ne',
    one_smul, smul_smul, add_assoc, ← add_smul]
  have c : b⁻¹ * ((a - b) * trace F / (d : ℝ)) +
      (a⁻¹ - b⁻¹) * (a * trace F) / (d : ℝ) = 0 := by
    field_simp
    ring
  rw [c, zero_smul, add_zero]

def localPair (d : ℕ) (κ μ : ℝ) : Pair d :=
  (law d (d * κ) (2 * μ), law d (d * κ)⁻¹ (2 * μ)⁻¹)

theorem local_inverses (hd : 0 < d) (hκ : 0 < κ) (hμ : 0 < μ) :
    inverses (localPair d κ μ).1 (localPair d κ μ).2 := by
  have ha : 0 < (d : ℝ) * κ := by positivity
  have hb : 0 < 2 * μ := by positivity
  refine ⟨law_pd hd ha hb, law_pd hd (inv_pos.mpr ha) (inv_pos.mpr hb), fun F =>
    ⟨law_inv_apply hd ha hb F, ?_⟩⟩
  simpa only [localPair, inv_inv] using law_inv_apply hd (inv_pos.mpr ha) (inv_pos.mpr hb) F

theorem isoCost_quad (κ μ : ℝ) (σ : Sign) (F : V d) :
    isoCost κ μ σ F = quad (pick (localPair d κ μ) σ) F := by
  cases σ <;> simp only [isoCost, power, pick, localPair, quad, law_apply,
    inner_add_right, tensor_inner_smul_right, inner_eye] <;> ring

/-- Bound each eigenvalue and its reciprocal by the same number. -/
def size (d : ℕ) (κ μ : ℝ) : ℝ :=
  max (max (d * κ) (d * κ)⁻¹) (max (2 * μ) (2 * μ)⁻¹)

theorem power_bounds (ha : 0 < a) (hh : max a a⁻¹ ≤ h) (σ : Sign) :
    h⁻¹ ≤ power σ a ∧ power σ a ≤ h := by
  obtain ⟨l, u⟩ := max_le_iff.mp hh
  cases σ with
  | plus => exact ⟨by simpa only [power, inv_inv] using inv_anti₀ (inv_pos.mpr ha) u, l⟩
  | minus => exact ⟨inv_anti₀ ha l, u⟩

theorem local_bracket (hd : 0 < d) (hκ : 0 < κ) (hμ : 0 < μ)
    (hh : size d κ μ ≤ h) : Bracket h (localPair d κ μ) := by
  intro σ F
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨l, u⟩ := max_le_iff.mp hh
  obtain ⟨hl₁, hu₁⟩ := power_bounds (mul_pos hd' hκ) l σ
  obtain ⟨hl₂, hu₂⟩ := power_bounds (mul_pos (by norm_num) hμ) u σ
  have hx : 0 ≤ trace F ^ 2 / (d : ℝ) := by positivity
  have hy : 0 ≤ ⟪F,F⟫_ℝ - trace F ^ 2 / (d : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by rw [mul_comm]; exact trace_sq_le F))
  rw [← isoCost_quad, ← real_inner_self_eq_norm_sq]
  unfold isoCost
  constructor
  · convert add_le_add (mul_le_mul_of_nonneg_right hl₁ hx)
      (mul_le_mul_of_nonneg_right hl₂ hy) using 1
    ring
  · convert add_le_add (mul_le_mul_of_nonneg_right hu₁ hx)
      (mul_le_mul_of_nonneg_right hu₂ hy) using 1
    ring

end IsotropicPhase

open IsotropicPhase
variable {κ₁ μ₁ κ₂ μ₂ : ℝ}

theorem twoPhase_stable (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f : ℝ) :
    Stable (twoPhase d κ₁ μ₁ κ₂ μ₂ f) := by
  classical
  rintro W ⟨s, hs, hf, rfl⟩ φ hφ
  refine ⟨φ ⁻¹' s, hs.preimage hφ.quasiMeasurePreserving, ?_, rfl⟩
  simpa only [Measure.real, hφ.measure_preimage hs] using hf

theorem twoPhase_good_stable (hd : 0 < d) (hκ₁ : 0 < κ₁) (hμ₁ : 0 < μ₁)
    (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) (f : ℝ) :
    (∃ h, ∀ W, twoPhase d κ₁ μ₁ κ₂ μ₂ f W → Good W h) ∧
      Stable (twoPhase d κ₁ μ₁ κ₂ μ₂ f) := by
  classical
  let h := max 1 (max (size d κ₁ μ₁) (size d κ₂ μ₂))
  have h₁ : size d κ₁ μ₁ ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : size d κ₂ μ₂ ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨h, ?_⟩, twoPhase_stable ..⟩
  rintro W ⟨s, hs, -, rfl⟩
  let P := s.piecewise (fun _ => localPair d κ₁ μ₁) (fun _ => localPair d κ₂ μ₂)
  refine ⟨le_max_left .., P, ?_, ?_, ?_⟩
  · exact AEStronglyMeasurable.piecewise hs aestronglyMeasurable_const aestronglyMeasurable_const
  · intro x
    by_cases hx : x ∈ s
    · simpa only [P, piecewise_eq_of_mem s _ _ hx] using
        And.intro (local_inverses hd hκ₁ hμ₁) (local_bracket hd hκ₁ hμ₁ h₁)
    · simpa only [P, piecewise_eq_of_notMem s _ _ hx] using
        And.intro (local_inverses hd hκ₂ hμ₂) (local_bracket hd hκ₂ hμ₂ h₂)
  · intro σ x F
    by_cases hx : x ∈ s <;> simp [P, hx, isoCost_quad]

end Milton.Bounds
