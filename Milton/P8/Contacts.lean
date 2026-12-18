import Milton.Companion.P8.Layers
import Milton.P8.Assembly
import Milton.P8.Templates

/-!
Explicit use of the common templates. For the original question, only
the two geometric inputs for the one-mode release remain here.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic

theorem lemma87_of_contacts (hp : PorousFrames) (hr : RigidReleaseContact) : Lemma87 :=
  lemma87_of_frames localTests hp hr

theorem answer_of_contacts (hp : PorousFrames) (hr : RigidReleaseContact) : Answer :=
  answer_of_frames localTests hp hr

theorem joint_iff_test_of_contacts {d : ℕ} {p : Phase} {D : Tensor d} {f : ℝ}
    (hp : PorousFrames) (hr : RigidReleaseContact)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) (T : Tensor d) :
    T ∈ joint p D f ↔ test p D f T :=
  joint_of_frames localTests hp hr hd hD hf hf1 T

theorem tensorTest_of_contacts {d : ℕ} {p : Phase} {D : Tensor d} {f : ℝ}
    (hp : PorousFrames) (hr : RigidReleaseContact)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) : tensorTest p D f :=
  tensorTest_of_release localTests
    (shortJoint_of_lemma87 (lemma87_of_contacts hp hr) hd p hD) hd hD hf hf1

theorem proposition88_of_lemma87 (hrel : Lemma87) : Proposition88 := by
  intro d hd p D hD f hf hf1 T
  exact joint_iff_test_of_release localTests (shortJoint_of_lemma87 hrel hd p hD) hd hD hf hf1 T

theorem proposition88_of_contacts (hp : PorousFrames) (hr : RigidReleaseContact) :
    Proposition88 :=
  proposition88_of_lemma87 (lemma87_of_contacts hp hr)

end Milton.P8
