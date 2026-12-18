import Milton.P4.TailY

/-!
An elementary count of powers of two through the cutoff, with the
constants deliberately rounded up. The last bound absorbs the band
count without taking a logarithm.
-/
noncomputable section
namespace Milton.P4

variable {b δ R : ℝ}

theorem scale_index {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∃ n : ℕ, y ≤ 2^n*x ∧ 2^n*x ≤ 2*y ∧ ∀ m : ℕ, m < n → 2^m*x < y := by
  have he : ∃ n : ℕ, y ≤ 2^n*x := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/x) (by norm_num : (1:ℝ) < 2)
    exact ⟨n, ((div_lt_iff₀ hx).mp hn).le⟩
  have hmin (m : ℕ) (hm : m < Nat.find he) : 2^m*x < y :=
    lt_of_not_ge (fun h => hm.not_ge (Nat.find_min' he h))
  refine ⟨_, Nat.find_spec he, ?_, hmin⟩
  cases h : Nat.find he with
  | zero => rw [pow_zero, one_mul]; linarith
  | succ m =>
    have hv := hmin m (by omega)
    rw [pow_succ]
    linarith

theorem count_aux (n : ℕ) : (n:ℝ)^12 ≤ 64^12 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ]
    by_cases hn : (n:ℝ) ≤ 63
    · exact (pow_le_pow_left₀ (by positivity) (show (n:ℝ)+1 ≤ 64 by linarith) _).trans
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
    have ha : (n:ℝ)+1 ≤ (33/32)*n := by linarith
    calc
      _ ≤ ((33/32)*(n:ℝ))^12 := pow_le_pow_left₀ (by positivity) ha _
      _ = (33/32:ℝ)^12 * (n:ℝ)^12 := mul_pow _ _ _
      _ ≤ 2 * (64^12 * 2^n) :=
        mul_le_mul (by norm_num) ih (by positivity) (by positivity)
      _ = _ := by ring

set_option maxRecDepth 4096 in
theorem count_bound (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : b ≤ δ^1000)
    {n : ℕ} (hn : 2^n*δ ≤ 4*tailScale b) :
    (n:ℝ)*Real.sqrt b ≤ 128*δ^250 := by
  have hbδ : b ≤ δ := by
    have hv := h.trans (pow_le_pow_of_le_one hδ.le hδ' (by decide : 1 ≤ 1000))
    rwa [pow_one] at hv
  have hs : (2:ℝ)^n * b^3 ≤ 256 := by
    have hc := (mul_le_mul_of_nonneg_left hbδ (by positivity : 0 ≤ (2:ℝ)^n)).trans hn
    rw [tailScale, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < b^2)] at hc
    linarith only [hc]
  have hc : (n:ℝ)^12 * b^3 ≤ 128^12 := by
    apply le_trans (mul_le_mul_of_nonneg_right (count_aux n) (by positivity))
    linarith only [hs]
  have he : ((n:ℝ)*Real.sqrt b)^12 ≤ (128*δ^250)^12 := by
    rw [mul_pow, show Real.sqrt b ^ 12 = b^3*b^3 by
      rw [show (12:ℕ) = 2*3+2*3 by decide, pow_add, pow_mul, Real.sq_sqrt hb.le],
      ← mul_assoc, mul_pow]
    have hd : b^3 ≤ (δ^250)^12 := by
      rw [← pow_mul, show 250*12 = 1000*3 by decide, pow_mul]
      exact pow_le_pow_left₀ hb.le h _
    exact mul_le_mul hc hd (by positivity) (by positivity)
  by_contra! hlt
  exact (pow_lt_pow_left₀ hlt (by positivity) (by decide : (12:ℕ) ≠ 0)).not_ge he

theorem sqrt_cube (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : b ≤ δ^1000) :
    Real.sqrt b ≤ δ^3 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hb.le, ← pow_mul]
  exact h.trans (pow_le_pow_of_le_one hδ.le hδ' (by decide))

end Milton.P4
