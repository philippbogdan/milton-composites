import Milton.P4.Spectrum
import Milton.P4.Coordinates

/-!
# Quantitative input from a scalar potential

Every choice below is pointwise. The coefficient fields being
approximated are continuous on a single closed cube.
-/

noncomputable section
namespace Milton.P4.Patch

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius

def gradientMatrix (ψ : Vec → ℝ) (z : Vec) : Mat :=
  1 + Potential.hess ψ z

/-- The small scalar needed in both projected error estimates. -/
def tolerance (b : ℝ) := b^2/1000

/-- Data before torus replication. A negative selection area on the
small cube offsets the possible positive loss elsewhere. -/
structure Design (L b x : ℝ) where
  ψ : Vec → ℝ
  smooth : ContDiff ℝ 2 ψ
  matched : Potential.Match ψ
  κ : ℝ
  α : ℝ
  ρ : ℝ
  gain : ℝ
  loss : ℝ
  radius : ρ ∈ Ioo (0:ℝ) 1
  nonneg : 0 ≤ gain
  area : loss + 64*x ≤ gain * ρ^3 / 2
  size : ∀ z ∈ Potential.cube, 6 * ‖gradientMatrix ψ z‖ ≤ L
  choose : ∀ z ∈ Potential.cube, ∃ s : Sample Mat,
    Mixture (gradientMatrix ψ z) s ∧
    ‖s.E id - κ • stress α (gradientMatrix ψ z)‖ ≤ tolerance b ∧
    2*b ≤ (s.E id).trace ∧ (s.E id).trace ≤ 1/2 ∧
    s.E Milton.P4.area ≤ loss ∧
    (‖z‖ < ρ → s.E Milton.P4.area ≤ loss - gain)

/-- Required relation between the minority fraction and the gap. -/
structure Scale (L b x : ℝ) : Prop where
  bound : 1 ≤ L
  pos : 0 < b
  small : b ≤ 1/3
  gap : b ≤ x
  product : 16 * L * b ≤ 1
  high : 140 * (4*L^3)^2 * b ≤ x
  weak : 192 * (4*L^3)^2 * b ≤ Real.sqrt b

def GeometricInput : Prop :=
  ∀ N : ℕ, 0 < N → ∀ ε : ℝ, 0 < ε →
    ∃ L b x : ℝ, Scale L b x ∧ x < ε ∧ x < 1 ∧ b ≤ x^N ∧ Nonempty (Design L b x)

end Milton.P4.Patch
