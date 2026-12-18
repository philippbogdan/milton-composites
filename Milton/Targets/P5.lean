import Milton.Defs.Planar
import Milton.Defs.TransportCell

noncomputable section
namespace Milton.P5
open MeasureTheory Milton.Transport Milton.Planar
open scoped Milton.Transport

/-- Each test specifies the two positive-definite conductivities and a load. -/
abbrev Test := {L : Bool → X 2 1 → ℝ // ∀ b, PD (L b)} × X 2 1

def cellLaw (x : Test) : ℝ := cellPower square x.1.val x.2

def treeLaw (t : Transport.Tree 2) (x : Test) : ℝ := treePower t x.1.val x.2

/-- One fixed cell law outside even the pointwise closure for all tree
depths, shares, fractions and unit normals. -/
def Answer : Prop :=
  MeasurableSet square ∧ volume.real square = f₀ ∧
    cellLaw ∉ closure (treeLaw '' {t | t.Valid})

end Milton.P5
