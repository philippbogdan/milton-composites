import Milton.Companion.P8.ExactCells
import Milton.P8.ExactPositive
import Milton.P8.Joint
import Milton.P8.Continuity

/-! The all-rank conclusion comes from the exterior construction.
For positive targets we repeat the measurement argument starting with
the prescribed full period and retain the separated closed holes. -/

namespace Milton.P8
open Milton.Elastic

theorem theorem89_of_release (hloc : LocalTests) (hrel : Lemma87)
    (h81 : Theorem81) : Theorem89 := by
  intro d hd C hC p D f hf hf1 T hs
  constructor
  · have hstrict : strictConclusion p D f := ((h81 d hd C hC p).2 f hf hf1).2.2.2.2.2
    obtain ⟨c,hf',hw,_⟩ := hstrict T hs
    exact ⟨c,hf',hw⟩
  · intro ht L
    have hD := material_pd p hC
    have hj : StrictJoint p D := strict_joint hloc (shortJoint_of_lemma87 hrel hd p hD) hd hD
    have hsrc : Tune.Source p D :=
      Tune.source_of_joint hd hD hloc (fun _ _ h h' ht hs => hj h h' ht hs)
    exact Tune.exact_positive hd hD ht hf hf1 hs hsrc (moving p hD) L

end Milton.P8
