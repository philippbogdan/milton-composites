import Milton.Defs.P3

namespace Milton.P3

/-- Characterization of all isotropic response laws in the exact-fraction
periodic closure through finite simultaneous Fourier trials. -/
def Answer : Prop :=
  ∀ f : ℝ, f ∈ Set.Icc (0 : ℝ) 1 → ∀ s : ℂ → ℂ,
    (Realizes f s ↔ DifferentiableOn ℂ s Ω ∧ Test f s)

end Milton.P3
