import Milton.Defs.Bounds

namespace Milton.P13
open Milton.Elastic Milton.Bounds

/-- The full interval, including both Hill bulk endpoints, for every
positive definite three-dimensional single crystal. -/
def Answer : Prop :=
  ∀ C : Tensor 3, pd C → ∃ S : Tensor 3, inverses C S ∧
    sharp (crystal C S) ((quad S (hydro 3))⁻¹ / 3) (quad C (hydro 3) / 3)

end Milton.P13
