import Milton.P8.Contacts
import Milton.P8.RigidFramework

/-! Rigid contact and the common insertions have been constructed.
The remaining input to the original closure question is the porous
frame releasing a single prescribed strain. -/

namespace Milton.P8

theorem lemma87_of_porousFrames (hp : PorousFrames) : Lemma87 :=
  lemma87_of_contacts hp rigidReleaseContact

theorem answer_of_porousFrames (hp : PorousFrames) : Answer :=
  answer_of_contacts hp rigidReleaseContact

end Milton.P8
