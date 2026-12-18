import Milton.Defs.P6

namespace Milton.P6

/-- Arithmetic of the stated finite tree. -/
def Construction : Prop :=
  valid six ∧ depth six = 6 ∧ frac six = 1/4 ∧
    ∀ z : ℂ, slit z → Safe six z ∧ eval six z = fun _ => K (1/4) (1/2) z

/-- The arc parameter is in range. The arc formula uses no zero
denominators and separates this response from each earlier one. -/
def Arc : Prop :=
  onArc (1/4) (1/2) ∧
  (∀ z : ℂ, slit z → ∀ u : ℝ, onArc (1/4) u → 1 + (u : ℂ) * (z - 1) ≠ 0) ∧
  ∀ z : ℂ, slit z → z ≠ 1 → ∀ v ∈ hist,
    K (1/4) (1/2) z ≠ K (1/4) v z

/-- The finite ideal hierarchy, before proving convergence of periodic cells. -/
def Ideal : Prop := Construction ∧ Arc

end Milton.P6
