import Milton.P8.Contacts
import Milton.P8.ExteriorRelease
import Milton.P8.Realize
import Milton.P8.Continuity

/-!
For the strict conclusion we require the common exterior preserving
the entire allowed range, including ranges of intermediate dimension.
The probes and tuning refer to the same solid law throughout.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic

theorem strictConclusion_of_joint {d : ℕ} {p : Phase} {D : Tensor d} {f : ℝ}
    (hloc : LocalTests) (hrel : Lemma87) (hp : PorousExteriors) (hr : RigidContact)
    (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf1 : f < 1) :
    strictConclusion p D f := by
  have hj : StrictJoint p D := strict_joint hloc (shortJoint_of_lemma87 hrel hd p hD) hd hD
  have hsrc : Tune.Source p D :=
    Tune.source_of_joint hd hD hloc (fun _ _ h h' ht hs => hj h h' ht hs)
  exact strict_of_exteriors hd hD hsrc (moving p hD) (all_exteriors hp hr hd p) hf hf1

theorem theorem81_of_exteriors (hp : PorousExteriors) (hr : RigidContact) :
    Theorem81 := by
  have hrel := lemma87_of_exteriors localTests hp hr
  apply theorem81_of_strict localTests hrel
  intro d hd D hD p f hf hf1
  exact strictConclusion_of_joint localTests hrel hp hr hd hD hf hf1

end Milton.P8
