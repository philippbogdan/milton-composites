import Milton.Defs.P8
import Mathlib.Data.Matrix.Mul

/-!
Finite systems of axial readings in a lattice basis. A hub has one
unknown infinitesimal rotation. An edge represents either one coordinate
period or the diagonal period. The diagonal uses coordinate zero as its
longitudinal coordinate. Rotations and inner products are physical.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic

variable {d : ℕ}

abbrev Dir (d : ℕ) := Option (Fin d)

def step : Dir d → X d
  | some j => Pi.single j 1
  | none => fun _ => 1

def axis [NeZero d] : Dir d → Fin d
  | some j => j
  | none => 0

def stretch (H : V d) (x : X d) : X d :=
  fun i => ∑ j, H.val (i,j) * x j

def Spin (A : X d →L[ℝ] X d) : Prop :=
  ∀ x, dotProduct x (A x) = 0

def Fits (L : Lattice d) (E : Finset (Dir d)) (b : Dir d → X d) (H : V d) : Prop :=
  ∃ A : X d →L[ℝ] X d, Spin A ∧
    ∀ i ∈ E, dotProduct (L (b i)) (stretch H (L (step i)) - A (L (step i))) = 0

/-- Realize the allowed strains by finitely many independent hubs,
using a single lattice. In dimension two there is just one hub. -/
def Readings [NeZero d] (R : Submodule ℝ (V d)) : Prop :=
  ∃ (k : ℕ) (L : Lattice d) (E : Fin k → Finset (Dir d))
    (b : Fin k → Dir d → X d), (d = 2 → k = 1) ∧
    (∀ h, ∀ i ∈ E h, b h i (axis i) ≠ 0) ∧
    ∀ H, H ∈ R ↔ ∀ h, Fits L (E h) (b h) H

end Milton.P8.Rigid
