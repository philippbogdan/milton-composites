import Milton.Defs.Porous

/-! The sharp statement for Problem 9, including all dimensions, common
cells, rates, sharpness and nonattainment. -/
namespace Milton.P9
open Milton.Elastic Milton.Porous Filter Set
open scoped Topology

def Sharp : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ κ μ : ℝ, 0 < κ → 0 < μ →
  ∀ D : Tensor d, pd D → isotropic D κ μ →
    ∃ (c : ℕ → Cell d) (K M : ℕ → ℝ) (C : ℝ) (n₀ : ℕ),
      corner D μ c K M ∧ 0 < C ∧ 0 < n₀ ∧
      (∀ n ≥ n₀, 0 < K n ∧ K n ≤ C / n ∧ 0 < μ - M n ∧ μ - M n ≤ C / n) ∧
      ∀ p : ℝ, 0 < p →
        IsLUB {r : ℝ | ∃ (s : Cell d) (k m : ℝ), pair s D k m ∧ r = m - p*k} μ ∧
        (∀ (s : Cell d) (k m : ℝ), pair s D k m → m - p*k < μ) ∧
        Tendsto (fun n => M n - p*K n) atTop (𝓝 μ)

end Milton.P9
