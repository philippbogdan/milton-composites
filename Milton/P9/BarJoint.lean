import Milton.P9.BarTrial
import Milton.P9.FiniteJoint

namespace Milton.P9
open Milton.Elastic
open scoped InnerProductSpace

theorem BarsAvailable.trial {d : ℕ} (hd : 2 ≤ d) (e : V d)
    (h : BarsAvailable (Submodule.span ℝ {e})ᗮ) : TrialAvailable e :=
  trial_of_finite e h (fun i _ hs ht hm hz => finite_joint hd i hs ht hm hz)

end Milton.P9
