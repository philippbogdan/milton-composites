import Milton.P9.Strict
import Milton.P9.Estimates
import Milton.Targets.P9

/-!
The exact cell theorem is applied inside the strict bound, one
positive-definite isotropic tensor at a time. All fractions are specified
before choosing any cells. A single sequence works for every penalty.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Porous Milton.P8 Filter
open scoped Topology

variable {d : ℕ} {D : Tensor d} {κ μ : ℝ}

def loss (n : ℕ) : ℝ := 1 / (3 + (n:ℝ))

theorem loss_pos (n : ℕ) : 0 < loss n := by unfold loss; positivity

theorem loss_half (n : ℕ) : loss n ≤ 1/2 := by
  rw [loss, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem loss_lim : Tendsto loss atTop (𝓝 0) :=
  (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).const_div_atTop 1

theorem frameFraction_lim (M : Tensor d) :
    Tendsto (fun n => frameFraction M (loss n)) atTop (𝓝 1) := by
  have hq : Tendsto (fun n => loss n / (2 * (1 + ‖M.inverse‖))) atTop (𝓝 0) := by
    simpa using loss_lim.div_const (2 * (1 + ‖M.inverse‖))
  simpa [frameFraction, Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add hq) (by norm_num)

theorem exact_deficit (κ μ p : ℝ) (n : ℕ) :
    μ - ((1 - loss n) * μ - p * (loss n * κ)) = (μ + p * κ) / (3 + (n:ℝ)) := by
  rw [loss]
  ring

/-- Application of the positive definite, single-cell part of the exact cells of Problem 8.
The statement separates the geometric input from the strict bound. -/
theorem corner_of_realization (hd : dimOK d) (hi : isotropic D κ μ)
    (hk : 0 < κ) (hm : 0 < μ)
    (realize : ∀ (f : ℝ) (T : Tensor d), 0 < f → f < 1 → pd T →
      strictBound .void D f T → ∃ c : Cell d, c.frac = f ∧ response c .void D T) :
    ∃ (R M : Tensor d) (c : ℕ → Cell d),
      root D R ∧ M ∈ moments .void R ∧ pd M ∧
      (∀ n, (c n).frac = frameFraction M (loss n)) ∧
      corner D μ c (fun n => loss n * κ) (fun n => (1 - loss n) * μ) := by
  obtain ⟨R,hR⟩ := root_exists (hi.pd hk hm)
  obtain ⟨M,hMom,hM⟩ := moments_pd_exists hd .void hR.1
  have hex (n : ℕ) : ∃ c : Cell d, c.frac = frameFraction M (loss n) ∧
      response c .void D (target d κ μ (loss n)) := by
    obtain ⟨h0,h1,hq,hsmall⟩ := frameFraction_bounds M (loss_pos n)
    exact realize _ _ h0 h1 (target_pd _ hk hm (loss_pos n) (loss_half n))
      (target_strict hi hk hm hR hMom hM (loss_pos n) (loss_half n) hq hsmall)
  choose c hc ht using hex
  refine ⟨R,M,c,hR,hMom,hM,hc,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨h0,h1,_⟩ := frameFraction_bounds M (loss_pos n)
    rw [hc]
    exact ⟨h0,h1,⟨_,ht n,iso_isotropic _ _ _⟩,mul_pos (loss_pos n) hk,
      mul_pos (by linarith [loss_half n]) hm,
      mul_lt_of_lt_one_left hm (sub_lt_self _ (loss_pos n))⟩
  · simpa only [hc] using frameFraction_lim M
  · simpa using loss_lim.mul_const κ
  · simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub loss_lim).mul_const μ

end Milton.P9
