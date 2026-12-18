import Milton.Defs.Planar
import Milton.Defs.TransportCell

/-! The two wells have zero centres. Milton's additive offsets are
allowed. We use the rank-one Jensen inequality on affine segments. -/
noncomputable section
namespace Milton.P1
open Milton.Transport Milton.Planar

def mean : X 2 4 :=
  let p := (1 - t * f₀) / 2
  ![![1/2 - 69*t/100, 0], ![0, 1/2 - 7*t/300], ![0, p], ![p, 0]]

def wells (L : Bool → X 2 4 → ℝ) (k : ℝ) (F : X 2 4) : ℝ :=
  min (L false F) (L true F + k)

def RankOneConvex (V : X 2 4 → ℝ) : Prop :=
  ∀ F H, (∃ n a, F - H = rankOne n a) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    V (θ • F + (1 - θ) • H) ≤ θ * V F + (1 - θ) * V H

/-- Supremum of the rank-one convex minorants at F. -/
def RW (W : X 2 4 → ℝ) (F : X 2 4) : ℝ :=
  sSup {r | ∃ V, RankOneConvex V ∧ (∀ H, V H ≤ W H) ∧ r = V F}

/-- Periodic quasiconvexification, with all four potentials on one torus. -/
def QW (W : X 2 4 → ℝ) (F : X 2 4) : ℝ :=
  sInf {r | ∃ g, Compatible g ∧ r = meanEnergy W F g}

end Milton.P1
