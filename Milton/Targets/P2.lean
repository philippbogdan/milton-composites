import Milton.Defs.Planar
import Milton.Defs.TransportCell

namespace Milton.P2
open MeasureTheory Milton.Transport Milton.Planar
open scoped Milton.Transport

/-- A physical two-potential tensor, identified by its power at every
load. The topology on quadratic forms is pointwise on all loads. -/
def Answer : Prop :=
  MeasurableSet square ∧ volume.real square = f₀ ∧
  ∃ M : ℝ, 1 ≤ M ∧ (∀ b, PD (phase M b)) ∧
    cellPower square (phase M) ∉ closure
      {P | ∃ t : Transport.Tree 2, t.Valid ∧ t.frac = f₀ ∧ P = treePower t (phase M)}

end Milton.P2
