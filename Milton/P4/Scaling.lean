import Milton.P4.Design
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A common small parameter gives a prescribed gap, a much smaller
minority fraction, a negative area balance and the error tolerance
needed for the two local selections.
-/
noncomputable section
namespace Milton.P4.Patch
open Filter
open scoped Topology

private theorem ev_power (c : ℝ) {d : ℝ} (hd : 0 < d) {m n : ℕ} (hm : m < n) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, c * δ^n ≤ d * δ^m := by
  have ht : Tendsto (fun δ : ℝ => c * δ^(n-m)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => c * δ^(n-m)) := by fun_prop
    simpa only [zero_pow (by omega : n-m ≠ 0), mul_zero] using
      (h.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with δ h hδ
  change 0 < δ at hδ
  rw [show δ^n = δ^(n-m)*δ^m by rw [← pow_add, Nat.sub_add_cancel hm.le], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.le (pow_nonneg hδ.le _)

theorem scaling {d D L : ℝ} (hd : 0 < d) (_hD : 0 < D) (hL : 1 ≤ L)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      let x := δ^14
      let b := δ^(14*N+20)
      Scale L b x ∧ x < ε ∧ x < 1 ∧ b ≤ x^N ∧
      d*δ ∈ Set.Ioo (0:ℝ) 1 ∧ D*δ^16 + 64*x ≤ (d*δ^10)*(d*δ)^3/2 ∧
      2*b ≤ d*δ^4 ∧ tolerance b ≤ (δ^4)^4 ∧
      D*(D*δ)^(28*N+60) ≤ tolerance b := by
  have q : 0 < d^4/4 := by positivity
  let n := 14*N+20
  have hn : 14 < n := by unfold n; omega
  filter_upwards [self_mem_nhdsWithin,
    ev_power 1 (by norm_num : (0:ℝ) < 1/3) (m := 0) (n := n) (by omega),
    ev_power 1 zero_lt_one (m := 14) (n := n) hn,
    ev_power (16*L) zero_lt_one (m := 0) (n := n) (by omega),
    ev_power (140*(4*L^3)^2) zero_lt_one (m := 14) (n := n) hn,
    ev_power ((192*(4*L^3)^2)^2) zero_lt_one (m := n) (n := n*2) (by omega),
    ev_power 1 (half_pos hε) (m := 0) (n := 14) (by decide),
    ev_power 1 (by norm_num : (0:ℝ) < 1/2) (m := 0) (n := 14) (by decide),
    ev_power 1 zero_lt_one (m := 14*N) (n := n) (by unfold n; omega),
    ev_power d (by norm_num : (0:ℝ) < 1/2) (m := 0) (n := 1) (by decide),
    ev_power D q (m := 13) (n := 16) (by decide),
    ev_power 64 q (m := 13) (n := 14) (by decide),
    ev_power 2 hd (m := 4) (n := n) (by omega),
    ev_power (1/1000) zero_lt_one (m := 4*4) (n := n*2) (by omega),
    ev_power (D*D^(28*N+60)) (by norm_num : (0:ℝ) < 1/1000) (m := n*2)
      (n := 28*N+60) (by unfold n; omega)] with δ hδ hs hg hp hh hw he hu hb hr hA hB ht hm hf
  change 0 < δ at hδ
  simp only [pow_zero, one_mul, mul_one, pow_one] at hs hg hp hh hw he hu hb hr hm
  refine ⟨⟨hL, pow_pos hδ _, hs, hg, hp, hh, ?_⟩, he.trans_lt (half_lt_self hε),
    hu.trans_lt (by norm_num), ?_, ⟨mul_pos hd hδ, hr.trans_lt (by norm_num)⟩,
    ?_, ht, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, ← pow_mul]
    exact hw
  · rw [← pow_mul]
    exact hb
  · apply (add_le_add hA hB).trans
    exact le_of_eq (by ring)
  · rw [tolerance, ← pow_mul, ← pow_mul, div_eq_inv_mul]
    simpa only [one_div] using hm
  · rw [tolerance, ← pow_mul, div_eq_inv_mul, mul_pow, ← mul_assoc]
    simpa only [one_div] using hf

end Milton.P4.Patch
