import Milton.Defs.Transport
import Milton.Defs.P6Cell

/-! Scalar conductivity in three dimensions. Whole laws are tested on
the positive real contrasts. The ordinary physical cell is fixed. -/

noncomputable section
namespace Milton.P4
open Milton.Transport
open scoped Milton.P6
open MeasureTheory

abbrev Ratio := Set.Ioi (0 : ℝ)

def scalarPhase (z : ℝ) (b : Bool) (F : X 3 1) : ℝ :=
  (if b then z else 1) * ∑ i, (F 0 i) ^ 2

def basisLoad (i : Fin 3) : X 3 1 := fun _ => Pi.single i 1

/-- One third of the full trace. Competing trees can be anisotropic. -/
def reading (t : Transport.Tree 3) (z : Ratio) : ℝ :=
  (∑ i, treePower t (scalarPhase z.val) (basisLoad i)) / 3

/-- A single cubical period and the exact equilibrium problem on each load.
Only the mean current is required to be isotropic. -/
def specimen (S : Set P6.T) (s : Ratio → ℝ) : Prop :=
  MeasurableSet S ∧ 0 < volume.real S ∧ volume.real S < 1 ∧
  ∀ z : Ratio, ∀ e : Fin 3 → ℂ, ∃ E J,
    P6.Solves S (z.val : ℂ) e E J ∧ ∀ i, P6.mean J i = (s z : ℂ) * e i

end Milton.P4
