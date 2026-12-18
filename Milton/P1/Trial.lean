import Milton.P1.Approx
import Milton.P1.Cell

/-!
A common upper bound at every sufficiently large anisotropy. The first
conclusion concerns the free-label two-well problem. The second is for
the two-potential conductor on the prescribed rectangular specimen.
-/
noncomputable section
namespace Milton.P1
open MeasureTheory Filter Milton.Transport Milton.Planar
open scoped Milton.Transport

theorem paired_bounds : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧
    QW (wells (law M) k) mean < 2*omega v rotated + (c₀ + 1/10^7*t^3) ∧
    cellPower square (phase M) u - cellPower square (phase M) v + k*f₀ <
      c₀ + 1/10^7*t^3 := by
  obtain ⟨h,hh,htrial⟩ := finite_trial
  filter_upwards [eventually_ge_atTop (1 : ℝ), htrial] with M hM hcost
  exact ⟨hM, (cell_upper hM primal_compatible hh).trans_lt hcost,
    lt_of_add_lt_add_left ((signed_upper hM primal_compatible hh).trans_lt hcost)⟩

theorem cell_gap : MeasurableSet square ∧ volume.real square = f₀ ∧
    ∃ M : ℝ, 1 ≤ M ∧ cellPower square (phase M) u - cellPower square (phase M) v + k*f₀ ≤
      c₀ + 1/10^7*t^3 := by
  obtain ⟨M,hM,-,hc⟩ := paired_bounds.exists
  exact ⟨Square.measurable_s,Square.volume_s,M,hM,hc.le⟩

end Milton.P1
