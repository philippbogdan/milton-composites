import Milton.P9.BranchStress
import Milton.P9.BranchBend

/-! Fixed closed joint with finite interface for all transverse motions. -/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic MeasureTheory Set Filter Topology

theorem Available.fixed {d : ℕ} {i : Fin d} {p : ℝ → ℝ}
    (ha : Available i p) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ J σ, FixedJoint i p J σ C := by
  obtain ⟨C,hC,hn⟩ := ha
  choose S s h using fun k => hn (generation k)
  refine ⟨80 * C,by positivity,joint i S,total i s 0,
    joint_shape (fun n => (h n).shape),joint_finite hd hC h,
    total_correct i (fun n => (h n).correct) 0,total_bound hd hC h 0,
    total_cauchy hd hC h,fun _ => eventual_zero h,?_⟩
  intro v hv ε hε
  obtain ⟨u,hu,hb⟩ := joint_bend hd hC h v hv ε hε
  exact ⟨u,hu.smooth,hu.left,hu.right,hb⟩

end Milton.P9.Branch
