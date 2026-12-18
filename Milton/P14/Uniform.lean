import Milton.Common.TwoPhase
import Milton.Defs.P8

/-!
Scalar data for the isotropic section of the extreme-phase tensor test.
The two response eigenvalues are stiffnesses for a void and compliances
for rigid material.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase

def responseEigen : Phase → ℝ → ℝ
  | .void, x => x
  | .rigid, x => x⁻¹

def momentEigen : Phase → ℝ → ℝ
  | .void, x => 1 - x
  | .rigid, x => x

def hydroShare (d : ℕ) (κ μ : ℝ) : ℝ := κ / (κ + bulkShift d μ)

def devShare (d : ℕ) (κ μ : ℝ) : ℝ := (d - hydroShare d κ μ) / q d

def phaseRoot (d : ℕ) (p : Phase) (κ μ : ℝ) : Tensor d :=
  law d (Real.sqrt (responseEigen p (d * κ))) (Real.sqrt (responseEigen p (2 * μ)))

def uniformMoment (d : ℕ) (p : Phase) (κ μ : ℝ) : Tensor d :=
  law d (momentEigen p (hydroShare d κ μ)) (momentEigen p (devShare d κ μ))

/-- The isotropic section of the LMI is determined by the uniform
direction moment. No assumption of geometric symmetry is imposed. -/
def UniformTest : Prop :=
  ∀ {d : ℕ}, (d = 2 ∨ d = 3) → ∀ p : Phase, ∀ {D T : Tensor d} {f κ μ x y : ℝ},
    0 < κ → 0 < μ → isotropic T x y → P8.root D (phaseRoot d p κ μ) →
    (P8.test p D f T ↔ psd T ∧
      P8.block (phaseRoot d p κ μ) f (uniformMoment d p κ μ) T)

end Milton.P14
