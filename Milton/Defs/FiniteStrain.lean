import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A finite, planar deformation experiment. Equal fractions are measured in
the reference square. Gradients live on the universal cover so that
periodicity of the fluctuation includes the matching of traces.
-/
noncomputable section
namespace Milton.FiniteStrain

open MeasureTheory Set
open scoped NNReal

abbrev Point := Fin 2 → ℝ
abbrev Gradient := Matrix (Fin 2) (Fin 2) ℝ

def square : Set Point := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The periodic extension uses these labels in each translated square.
The set carries the phase with c = 0 and the rest has c = 1/2. -/
def layout (S : Set Point) : Prop :=
  S ⊆ square ∧ NullMeasurableSet S volume ∧ volume.real S = 1 / 2

def stack : Set Point := {x ∈ square | x 1 < 1 / 2}

/-- Area ratio J and dimensionless engineering shear γ. -/
def affine (J γ : ℝ) (x : Point) : Point :=
  ![Real.sqrt J * (x 0 + γ * x 1), Real.sqrt J * x 1]

/-- The Jacobian is the derivative of one injective Lipschitz map.
No average identity for the determinant is assumed. -/
def deformation (J γ : ℝ) (y : Point → Point) (F : Point → Gradient) : Prop :=
  Function.Injective y ∧
  (∃ L : ℝ≥0, LipschitzWith L y) ∧
  (∀ (n : Fin 2 → ℤ) (x : Point),
    y (x + fun i => (n i : ℝ)) = y x + affine J γ (fun i => (n i : ℝ))) ∧
  (∀ᵐ x ∂volume, ∃ A : Point →L[ℝ] Point, HasFDerivAt y A x ∧
    ∀ i j, F x i j = A (Pi.single j 1) i) ∧
  (∀ᵐ x ∂volume.restrict square, 0 < (F x).det)

inductive Law where
  | linear
  | root

def g : Law → ℝ → ℝ
  | .linear, j => (1 + j) / 2
  | .root, j => Real.sqrt j

def h (j : ℝ) : ℝ := 2 * (j + j⁻¹ - 2) / 9

/-- Frame-indifferent planar law evaluated only at positive determinant. -/
def density (ℓ : Law) (c : ℝ) (F : Gradient) : ℝ :=
  h F.det + ((F 0 0 - F 1 1)^2 + (F 0 1 + F 1 0)^2) / (2 * (c + g ℓ F.det))

def energy (ℓ : Law) (S : Set Point) (F : Point → Gradient) (x : Point) : ℝ :=
  density ℓ (Sᶜ.indicator (fun _ => (1 / 2 : ℝ)) x) (F x)

/-- Restrict to finite costs to prevent Lean's integral default on
nonintegrable functions from entering the comparison class. -/
def costs (ℓ : Law) (S : Set Point) (J γ : ℝ) : Set ℝ :=
  {r | ∃ y F, deformation J γ y F ∧ IntegrableOn (energy ℓ S F) square volume ∧
    r = ∫ x in square, energy ℓ S F x}

/-- The candidate minimum over layouts, including the horizontal stack. -/
def bound (ℓ : Law) (J γ : ℝ) : ℝ :=
  h J + J * γ^2 / (2 * (1 / 4 + g ℓ J))

end Milton.FiniteStrain
