import Milton.Defs.Transport
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi

/-! Problem 2 uses a fixed energy law on two columns. Problem 1 uses
the same small parameter and rectangular volume ratio to set its mean. -/
noncomputable section
namespace Milton.Planar

open Milton.Transport

def t : ℝ := 1 / 10^8
def f₀ : ℝ := 11/25

/-- False is the background, true is the phase of volume fraction f₀. -/
def phase (M : ℝ) (b : Bool) (F : X 2 2) : ℝ :=
  (F 0 0)^2 + M * (F 0 1)^2 + M * (F 1 0)^2 + (F 1 1)^2 +
    (if b then 2 * t * F 0 0 * F 1 1 else 0)

variable {m : ℕ}

def dot (F H : X 2 m) : ℝ := ∑ j, ∑ i, F j i * H j i

/-- Positive definite homogeneous quadratic energy of a self-adjoint law. -/
def PD (L : X 2 m → ℝ) : Prop :=
  (∃ A : X 2 m →ₗ[ℝ] X 2 m, (∀ F H, dot F (A H) = dot (A F) H) ∧
    ∀ F, L F = dot F (A F)) ∧ ∀ F, F ≠ 0 → 0 < L F

end Milton.Planar
