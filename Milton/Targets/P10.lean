import Milton.Defs.Porous

namespace Milton.P10
open Milton.Elastic Milton.Porous Filter
open scoped Topology

/-- No isotropic cell attains the supremum. The sequence of Problem 9
approaches it for every fixed positive penalty, without resampling. -/
def Answer : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ κ μ : ℝ, 0 < κ → 0 < μ →
    (∀ D : Tensor d, pd D → isotropic D κ μ →
      ∀ (s : Cell d) (k m : ℝ), pair s D k m →
        ∀ p : ℝ, 0 < p → m - p * k < μ) ∧
    (∃ D : Tensor d, pd D ∧ isotropic D κ μ ∧
      ∃ c K M, corner D μ c K M ∧ ∀ p : ℝ, 0 < p →
        Tendsto (fun n => M n - p * K n) atTop (𝓝 μ))

end Milton.P10
