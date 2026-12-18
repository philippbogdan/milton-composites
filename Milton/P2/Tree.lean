import Milton.Common.Fork
import Milton.P2.Gap

/-! Uniform signed separation on all finite laminate trees. -/
namespace Milton.P2

open Milton.Transport Milton.Planar

theorem tree_gap (M : ℝ) (hM : 1 ≤ M) (T : Tree 2) (hT : T.Valid) :
    c₀ + 5/10^7*t^3 ≤ treePower T (phase M) u - treePower T (phase M) v + k*T.frac :=
  gap_of_fork M hM T hT (Tree.fork hT (selectors hM))

end Milton.P2
