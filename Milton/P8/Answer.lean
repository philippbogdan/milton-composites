import Milton.P8.AfterRigid
import Milton.P9.Frame

/-! Release in joint closure followed by a separate correction to
the prescribed elastic fraction. -/

namespace Milton.P8

theorem lemma87 : Lemma87 :=
  lemma87_of_porousFrames porousFrames

theorem answer : Answer :=
  answer_of_porousFrames porousFrames

end Milton.P8
