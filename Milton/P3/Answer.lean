import Milton.Targets.P3
import Milton.P3.Analytic
import Milton.P3.Compact
import Milton.P3.Finite

/-!
All spatial scalar laws in the exact-fraction periodic closure.
Every finite certificate has a single common phase mask for all experiments.
The converse builds a single sequence before specifying a contrast or a load.
-/
namespace Milton.P3

theorem answer : Answer := by
  intro f hf s
  constructor
  · intro h
    exact ⟨realizes_analytic h, finite_test (realizes_finite h)⟩
  · rintro ⟨hs,ht⟩
    exact finite_realizes hs.continuousOn (test_finite hf ht)

end Milton.P3
