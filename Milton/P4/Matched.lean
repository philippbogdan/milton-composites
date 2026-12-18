import Milton.P4.Pinning

/-!
# Bounds on the potential, the stress determinant and its Hessian
-/
noncomputable section
namespace Milton.P4.Patch
open Potential
open scoped Matrix.Norms.Frobenius

theorem Scaled.add {f g : Vec → ℝ} {z : Vec} {A B r : ℝ} {n : ℕ}
    (h₁ : Scaled n A r f z) (h₂ : Scaled n B r g z)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : Scaled n (A+B) r (f+g) z := by
  have hd := hf.differentiable (by norm_num) z
  have he := hg.differentiable (by norm_num) z
  constructor
  · rw [Pi.add_apply,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁.value h₂.value)
  · rw [fderiv_add hd he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁.grad h₂.grad)
  · change ‖hess (fun y => f y + g y) z‖ ≤ _
    rw [hess_add hf hg,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁.second h₂.second)

namespace Profile

structure Matched (m : ℕ) (D E κ δ : ℝ) (f q : Vec → ℝ) (z : Vec) : Prop where
  offset : Scaled 6 D (δ+‖z‖) f z
  control : Scaled 2 D (δ+‖z‖) q z
  lower : Lower (hess q z) slope
  negative : ‖z‖ ≤ slope*δ → q z ≤ -slope*δ^2
  positive : δ ≤ slope*‖z‖ → slope*‖z‖^2 ≤ q z
  close : ‖gradientMatrix (potential+f) z - center‖ ≤ 1/20
  identity : q z = (stress (a^2-δ^2) (gradientMatrix (potential+f) z)).det
  error : |(gradientMatrix (potential+f) z -
    κ • stress (a^2-δ^2) (gradientMatrix (potential+f) z)).det| ≤ E*D*(δ+‖z‖)^m

variable {m : ℕ} {C R E κ δ : ℝ} {f q : Vec → ℝ} {z : Vec}

private theorem restored {A : ℝ} (hd : 0 < δ) (hr : δ+‖z‖ ≤ 1)
    (hc : 1 ≤ C) (hqm : Scaled 2 A (δ+‖z‖) (quadratic δ) z)
    (hq : ContDiff ℝ 2 q) (he : Scaled 3 C (δ+‖z‖) (fun y => q y - quadratic δ y) z)
    (hsmall : C*(δ+‖z‖) ≤ smallWeight/8) :
    Scaled 2 (C+A) (δ+‖z‖) q z ∧ Lower (hess q z) slope := by
  let e := fun y => q y - quadratic δ y
  have hu : ContDiff ℝ 2 (quadratic δ) := (quadratic_order.smooth δ).of_le (by simp)
  have hv : ContDiff ℝ 2 e := hq.sub hu
  have heq : q = e + quadratic δ := by funext y; simp [e]
  have hp {i j : ℕ} (hij : i ≤ j) : C*(δ+‖z‖)^j ≤ C*(δ+‖z‖)^i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hr hij) (by linarith)
  have he' : Scaled 2 C (δ+‖z‖) e z :=
    ⟨he.value.trans (hp (by decide)),he.grad.trans (hp (by decide)),
      he.second.trans (hp (by decide))⟩
  rw [heq]
  refine ⟨he'.add hqm hv hu,?_⟩
  change Lower (hess (fun y => e y + quadratic δ y) z) _
  rw [hess_add hv hu]
  have h₁ : ‖hess e z‖ ≤ smallWeight/8 := by
    exact he.second.trans (by simpa using hsmall)
  exact ((lower_norm _).add (quadratic_lower _ _)).mono
    (by linarith only [h₁, slope_bounds.2.1, weight_bounds.1])

/-- Shrink the neighborhood once, before choosing the small parameters. -/
theorem matched_neighborhood (hc : 1 ≤ C) (hr : 0 < R) :
    ∃ D R' : ℝ, 1 ≤ D ∧ 0 < R' ∧ R' ≤ 1 ∧
    ∀ {m : ℕ} {E κ δ : ℝ} {f q : Vec → ℝ} {z : Vec},
      Germ m C R E κ δ f q → 0 < δ → 0 ≤ E → δ+‖z‖ ≤ R' → Matched m D E κ δ f q z := by
  obtain ⟨A,hA,ha⟩ := quadratic_order.scaled
  obtain ⟨B,hB,hb⟩ := base_close
  let D := C+A+B
  have hD : 1 ≤ D := by unfold D; linarith
  have hD' : 0 < D := by linarith
  let R' := min (min R 1) (min (smallWeight/8/D) ((1/20)/D))
  have hw := weight_bounds.1
  refine ⟨D,R',hD,by unfold R'; positivity,
    (min_le_left _ _).trans (min_le_right _ _),?_⟩
  intro m E κ δ f q z hg hd he hz
  have ht : 0 ≤ δ+‖z‖ := by positivity
  obtain ⟨⟨hr,h₁⟩,h₂,h₃⟩ := (show (δ+‖z‖ ≤ R ∧ δ+‖z‖ ≤ 1) ∧
      δ+‖z‖ ≤ smallWeight/8/D ∧ δ+‖z‖ ≤ (1/20)/D by
    simpa only [R', le_min_iff] using hz)
  have hcD : C ≤ D := by unfold D; linarith
  have hw' : C*(δ+‖z‖) ≤ smallWeight/8 := by
    linarith only [(le_div_iff₀ hD').mp h₂, mul_le_mul_of_nonneg_right hcD ht]
  obtain ⟨hf,hq,hs,hdet⟩ := hg.estimates z hr
  obtain ⟨hp,hP⟩ := restored hd h₁ hc (ha _ _ hd h₁) hg.smoothQ hq hw'
  obtain ⟨hn,hx⟩ := signs hd hw' hq.value
  refine ⟨hf.mono hcD ht, hp.mono (by unfold D; linarith) ht, hP, hn, hx, ?_, hs, ?_⟩
  · have hu : gradientMatrix (potential+f) z = base δ z + hess f z := by
      change 1 + hess (fun y => potential y + f y) z =
        1 + hess potential z + hess f z
      rw [hess_add (potential_smooth.of_le (by simp)) hg.smooth,add_assoc]
    rw [hu,add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have hv : C*(δ+‖z‖)^4 ≤ C*(δ+‖z‖) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one ht h₁ (by decide)) (by linarith)
    have h₄ : B+C ≤ D := by unfold D; linarith
    refine (add_le_add (hb δ z hd h₁) (hf.second.trans hv)).trans ?_
    linarith only [(le_div_iff₀ hD').mp h₃, mul_le_mul_of_nonneg_right h₄ ht]
  · exact hdet.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcD he)
      (by positivity))

end Profile
end Milton.P4.Patch
