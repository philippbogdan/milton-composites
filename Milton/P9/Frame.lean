import Milton.P9.PlanarTrial
import Milton.P9.SpatialBars
import Milton.P9.SpatialReduction
import Milton.P9.BarJoint

/-! Common one-mode porous frames. The planar case diagonalizes one
strain. Higher dimensions use the common change of coordinates on a
basis of the perpendicular stress space. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8

theorem spatialBars {d : ℕ} (hd : 3 ≤ d) : SpatialBars d := by
  intro κ inst R hR S h
  exact spatial_bars hd hR S h

theorem porousFrames_all : ∀ d : ℕ, 2 ≤ d → ∀ e : V d, ‖e‖ = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ c K, PorousFrame e ε c K := by
  intro d hd e he
  rcases eq_or_lt_of_le hd with h | h
  · subst d
    exact porousFrames_plane e he
  · exact porousFrames_spatial_of_bars hd (spatialBars h) (BarsAvailable.trial hd) e

end Milton.P9

namespace Milton.P8

theorem porousFrames : PorousFrames :=
  fun d hd => P9.porousFrames_all d (by rcases hd with rfl|rfl <;> decide)

end Milton.P8
