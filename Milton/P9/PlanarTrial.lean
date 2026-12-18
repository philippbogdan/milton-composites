import Milton.P9.PlanarDiagonal
import Milton.P9.BarJoint
import Milton.P9.PlanarReduction

/-! Release of an arbitrary unit planar strain using the diagonal
construction in principal axes. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic

theorem porousFrames_plane (e : V 2) (he : ‖e‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ c K, P8.PorousFrame e ε c K :=
  porousFrames_plane_of_bars planeDiagonal (BarsAvailable.trial (by decide)) e he ε hε

end Milton.P9
