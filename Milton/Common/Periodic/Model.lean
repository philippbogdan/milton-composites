import Milton.Defs.Bounds

/-! Shared hypotheses for the positive elliptic cell calculations. -/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory

variable {d : ℕ}

/-- Common two-sided estimate for both quadratic forms on all loads. -/
def Bracket (h : ℝ) (p : Pair d) : Prop :=
  ∀ σ F, h⁻¹ * ‖F‖^2 ≤ quad (pick p σ) F ∧ quad (pick p σ) F ≤ h * ‖F‖^2

/-- Local stiffness and compliance are measurable, uniformly elliptic and
mutually inverse. The same field supplies both costs. -/
def Good (W : Density d) (h : ℝ) : Prop :=
  1 ≤ h ∧ ∃ P : T d → Pair d, AEStronglyMeasurable P volume ∧
    (∀ x, inverses (P x).1 (P x).2 ∧ Bracket h (P x)) ∧
    ∀ σ x F, W σ x F = quad (pick (P x) σ) F

/-- Measurable reparametrizations preserving normalized volume retain the
layout constraints, in particular exact volume fractions. -/
def Stable (A : Family d) : Prop :=
  ∀ ⦃W⦄, A W → ∀ ⦃φ : T d → T d⦄, MeasurePreserving φ volume volume →
    A (fun σ x => W σ (φ x))

/-- Simultaneous energy reading for an effective pair. -/
def reading (B : Loads d) (ε η : Sign) (r : ℝ) (p : Pair d) : ℝ :=
  r * quad (pick p ε) (hydro d) +
    (∑ i, quad (pick p η) (B.dev i)) / (q d : ℝ)

end Milton.Bounds
