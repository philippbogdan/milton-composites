import Milton.P9.Estimates

/-! The set of penalized readings over the entire cell class. -/
noncomputable section
namespace Milton.P10
open Milton.Elastic Milton.Porous Milton.P9 Set Filter

variable {d : ℕ} {D : Tensor d} {κ μ p : ℝ}

def readings (D : Tensor d) (p : ℝ) : Set ℝ :=
  {r | ∃ (c : Cell d) (k m : ℝ), pair c D k m ∧ r = m - p*k}

theorem strict_upper (hd : 2 ≤ d) (hi : isotropic D κ μ) (hk : 0 < κ) (hm : 0 < μ)
    (hp : 0 < p) : ∀ r ∈ readings D p, r < μ := by
  rintro r ⟨_, _, _, h, rfl⟩
  exact penalty_lt hd hk hm (hi.pd hk hm) hi h hp

theorem not_attained (hd : 2 ≤ d) (hi : isotropic D κ μ) (hk : 0 < κ) (hm : 0 < μ)
    (hp : 0 < p) : μ ∉ readings D p :=
  fun he => (lt_irrefl μ) (strict_upper hd hi hk hm hp _ he)

theorem sharp_of_corner (hd : 2 ≤ d) (hi : isotropic D κ μ) (hk : 0 < κ) (hm : 0 < μ)
    (hp : 0 < p) {c : ℕ → Cell d} {K M : ℕ → ℝ} (hc : corner D μ c K M) :
    IsLUB (readings D p) μ := by
  refine ⟨fun r hr => (strict_upper hd hi hk hm hp r hr).le, fun b hb => ?_⟩
  apply le_of_tendsto (penalty_tendsto hc p)
  exact Eventually.of_forall fun n =>
    hb (show M n - p * K n ∈ readings D p from ⟨c n, K n, M n, (hc.1 n).2.2.1, rfl⟩)

end Milton.P10
