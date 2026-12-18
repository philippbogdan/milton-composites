import Milton.P1.Trial
import Milton.P2.Tree

/-!
Milton's Problem 1. Both quadratic parts are positive definite, with
zero centres and offsets 0 and k. All compatible fields use four
potentials on one planar torus. Every label fraction is allowed in
the rank-one convex comparison.
-/
noncomputable section
namespace Milton.P1
open Filter Milton.Planar

theorem rank_lower (M : ℝ) (hM : 1 ≤ M) :
    2*omega v rotated + (c₀ + 5/10^7*t^3) ≤ RW (wells (law M) k) mean :=
  transfer_lower hM (Milton.P2.tree_gap M hM)

/-- A uniform positive gap for all sufficiently large finite M. -/
theorem well_gap : ∀ᶠ M : ℝ in atTop, (∀ i, PD (law M i)) ∧
    QW (wells (law M) k) mean + 4/10^31 < RW (wells (law M) k) mean := by
  filter_upwards [paired_bounds] with M h
  obtain ⟨hM,hq,-⟩ := h
  refine ⟨law_PD hM, lt_of_lt_of_le ?_ (rank_lower M hM)⟩
  have he : (1:ℝ)/10^7*t^3 + 4/10^31 = 5/10^7*t^3 := by norm_num [t]
  linarith only [hq,he]

theorem answer : Answer := by
  obtain ⟨M,hM,h⟩ := well_gap.exists
  exact ⟨law M,k,hM,(lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 4/10^31)).trans h⟩

end Milton.P1
