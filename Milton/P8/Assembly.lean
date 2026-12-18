import Milton.P8.Joint
import Milton.P8.Release

/-!
The original question needs local probes and one released mode.
These implications keep the hypotheses of the underlying geometric
constructions explicit.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic

theorem answer_of_frames (hloc : LocalTests) (hp : PorousFrames)
    (hr : RigidReleaseContact) : Answer :=
  answer_of_lemma87 hloc (lemma87_of_frames hloc hp hr)

theorem joint_of_frames {d : ℕ} {p : Phase} {D : Tensor d} {f : ℝ}
    (hloc : LocalTests) (hp : PorousFrames) (hr : RigidReleaseContact)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) (T : Tensor d) :
    T ∈ joint p D f ↔ test p D f T :=
  joint_iff_test_of_release hloc
    (shortJoint_of_lemma87 (lemma87_of_frames hloc hp hr) hd p hD) hd hD hf hf1 T

end Milton.P8
