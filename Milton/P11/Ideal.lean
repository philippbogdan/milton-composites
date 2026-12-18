import Milton.P11.Faces
import Milton.P11.ProfileCut

/-! Reference quadratic and the trace of the periodic Airy correction. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic

def baseEdge (e : Face) (z : X 2) :=
  ca e.1 * quartic (along e z) -
    (-(ca e.1) * (offset e z)^2 / 2 + ca e.1 * (along e z)^2 / 6 -
      da e.1 * offset e z * along e z)

def macroQuad (ε : ℝ) (z : X 2) :=
  -(horiz z)^2/2 + (vert z)^2/6 - ε * horiz z * vert z

end Milton.P11
