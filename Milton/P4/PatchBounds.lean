import Milton.P4.Quadratic
import Milton.P4.PolynomialBounds
import Milton.P4.Blend
import Milton.P4.LiftEigenvalues

/-!
# Local estimates before lifting

The error multiplier E may vanish. A single estimate covers the finite
polynomial correction and a possible exact solution on a neighborhood.
-/

noncomputable section
namespace Milton.P4.Patch

open Potential
open scoped Matrix.Norms.Frobenius

/-- Through second derivatives, with a coefficient fixed on the neighborhood. -/
structure Scaled (n : ℕ) (C r : ℝ) (f : Vec → ℝ) (z : Vec) : Prop where
  value : |f z| ≤ C*r^n
  grad : ‖fderiv ℝ f z‖ ≤ C*r^(n-1)
  second : ‖hess f z‖ ≤ C*r^(n-2)

theorem Scaled.mono {n : ℕ} {C D r : ℝ} {f : Vec → ℝ} {z : Vec}
    (hf : Scaled n C r f z) (h : C ≤ D) (hr : 0 ≤ r) : Scaled n D r f z :=
  ⟨hf.value.trans (by gcongr),hf.grad.trans (by gcongr),hf.second.trans (by gcongr)⟩

theorem Vanish.scaled {n : ℕ} {f : Poly} (hf : Vanish n f) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ z, 0 < δ → δ + ‖z‖ ≤ 1 → Scaled n C (δ+‖z‖) (f δ) z := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hf.gradBound
  obtain ⟨C,hC,hc⟩ := hf.hessBound
  refine ⟨A+B+C,by positivity,?_⟩
  intro δ z hd hz
  have hh : |δ| + ‖z‖ ≤ 1 := by rwa [abs_of_pos hd]
  have h₁ := ha δ z hh
  have h₂ := hb δ z hh
  have h₃ := hc δ z hh
  rw [abs_of_pos hd] at h₁ h₂ h₃
  exact ⟨h₁.trans (by gcongr; linarith), h₂.trans (by gcongr; linarith),
    h₃.trans (by gcongr; linarith)⟩

namespace Profile

/-- The potential increment f is relative to the polynomial background.
The function q is the stress determinant on the specified neighborhood. -/
structure Germ (m : ℕ) (C R E κ δ : ℝ) (f q : Vec → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  smoothQ : ContDiff ℝ 2 q
  estimates : ∀ z : Vec, δ + ‖z‖ ≤ R →
    let G := gradientMatrix (potential+f) z
    let S := stress (a^2-δ^2) G
    Scaled 6 C (δ+‖z‖) f z ∧
    Scaled 3 C (δ+‖z‖) (fun y => q y - quadratic δ y) z ∧
    q z = S.det ∧ |(G - κ • S).det| ≤ E*C*(δ+‖z‖)^m

theorem withHessian_base {f : Poly} (hf : Vanish 6 f) (δ : ℝ) (z : Vec) :
    gradientMatrix (potential + f δ) z = withHessian base f δ z := by
  change 1 + hess (fun y => potential y + f δ y) z =
    1 + hess potential z + hess (f δ) z
  rw [hess_add (potential_smooth.of_le (by simp)) ((hf.smooth δ).of_le (by simp)),add_assoc]

theorem determinant_error {f : Poly} (hf : Vanish 6 f) :
    Vanish 3 (fun δ z => determinant (withHessian base f) δ z - quadratic δ z) := by
  have hh := ((base_anchor.shift (n := 4) hf).stress_agree alpha_poly).det
  convert (hh.error.lower (show 3 ≤ 4 by decide)).add stress_quadratic using 1
  funext δ z
  unfold determinant stressField
  ring

theorem finite_germ (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ f q : Vec → ℝ, Germ m C 1 1 (δ^4) δ f q := by
  obtain ⟨f,hf,hg⟩ := approximate base_anchor (by norm_num [s,a]) alpha_poly det_vanish m
  have he := determinant_error hf
  have hq : Vanish 2 (determinant (withHessian base f)) := by
    convert (he.lower (show 2 ≤ 3 by decide)).add quadratic_order using 1
    funext δ z
    ring
  obtain ⟨A,hA,ha⟩ := hf.scaled
  obtain ⟨B,hB,hb⟩ := he.scaled
  obtain ⟨C,hC,hc⟩ := hg.bound
  let D := 1+A+B+C
  refine ⟨D,by unfold D; linarith,fun δ hd => ⟨f δ,determinant (withHessian base f) δ,
    (hf.smooth δ).of_le (by simp), (hq.smooth δ).of_le (by simp),?_⟩⟩
  intro z hz
  dsimp only
  rw [withHessian_base hf]
  have h₀ : 0 ≤ δ + ‖z‖ := by positivity
  refine ⟨(ha δ z hd hz).mono (by unfold D; linarith) h₀,
    (hb δ z hd hz).mono (by unfold D; linarith) h₀,rfl,?_⟩
  have hh := hc δ z (by rwa [abs_of_pos hd])
  rw [abs_of_pos hd] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith) (by positivity))

theorem base_close :
    ∃ C : ℝ, 0 < C ∧ ∀ δ z, 0 < δ → δ+‖z‖ ≤ 1 →
      ‖base δ z - center‖ ≤ C * (δ+‖z‖) := by
  have he : anchor s = center := by norm_num [anchor,center,s,a]
  obtain ⟨C,hC,h⟩ := Vanish.matrixBound (n := 1) (A := fun δ z => base δ z - anchor s)
    (fun i j => (base_anchor i j).error)
  refine ⟨C,hC,fun δ z hd hz => ?_⟩
  have hh := h δ z (by rwa [abs_of_pos hd])
  rwa [abs_of_pos hd,pow_one,he] at hh

end Profile
end Milton.P4.Patch
