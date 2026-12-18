import Milton.Defs.P7

namespace Milton.P7

/-- The same periodic replacement has the complete doubly coated disk law
and attains the optimal worst-direction loss for the indicated pair. -/
def Answer : Prop :=
  (∃ s, Inclusion s ∧ DiskLaw s ∧
    Effective (LinearEquiv.refl ℝ _) s metal host (scalar (4 * Complex.I))) ∧
  sharpBound

end Milton.P7
