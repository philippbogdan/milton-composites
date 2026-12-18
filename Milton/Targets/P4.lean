import Milton.Defs.P4

namespace Milton.P4

/-- The product topology allows every finite list of real readings.
One valid tree must serve the list, with no restriction on its fraction. -/
def Answer : Prop :=
  ∃ S s, specimen S s ∧ s ∉ closure (reading '' {t | t.Valid})

end Milton.P4
