import Milton.P9.Branch
import Milton.P9.BranchNodes

namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set
open scoped ContDiff

theorem bar_joint_all {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ (J : Set (X d)) (σ : ℕ → Field d), FixedJoint i p J σ C :=
  (Branch.nodes_available_all hd i hs ht hm hz).fixed hd

theorem bar_joint {d : ℕ} (hd : dimOK d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ (J : Set (X d)) (σ : ℕ → Field d), FixedJoint i p J σ C :=
  bar_joint_all (by rcases hd with rfl|rfl <;> decide) i hs ht hm hz

end Milton.P9
