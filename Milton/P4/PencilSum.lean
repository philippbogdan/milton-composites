import Milton.P4.PencilBand

/-!
No bound on a tree's size or on the largest entry of W occurs in
the final estimate. Finiteness is used only to end a geometric sum.
-/
noncomputable section
namespace Milton.P4
open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β R r : ℝ} {s : Sample (Label b)}

def wOutside (R : ℝ) (i : Label b) := (1-i.χ) * sqTail R i.high

theorem wOutside_nonneg (R : ℝ) (i : Label b) : 0 ≤ wOutside R i :=
  mul_nonneg (sub_nonneg.mpr i.χ_le) (sqTail_nonneg _ _)

theorem w_step (R : ℝ) (i : Label b) :
    wOutside R i ≤ wBand R i + wOutside (2*R) i := by
  have hb : 0 ≤ wBand R i := mark_nonneg _ (sq_nonneg _)
  by_cases hc : i.χ = 0
  · rw [wOutside, wOutside, hc, sub_zero, one_mul, one_mul]
    rcases lt_or_ge i.high R with h|h
    · rw [sqTail_zero h]
      exact add_nonneg hb (sqTail_nonneg _ _)
    rw [sqTail_sq h]
    rcases lt_or_ge i.high (2*R) with h'|h'
    · rw [wBand, mark_eq (show wLabel R i from ⟨hc,h,h'.le⟩)]
      exact le_add_of_nonneg_right (sqTail_nonneg _ _)
    rw [sqTail_sq h']
    exact le_add_of_nonneg_left hb
  have he : i.χ = 1 := by unfold χ at *; split at hc <;> simp_all
  simp only [wOutside, he, sub_self, zero_mul, add_zero]
  exact hb

theorem tail_ends (s : Sample (Label b)) :
    ∃ M : ℝ, ∀ R : ℝ, M < R → s.E (wOutside R) = 0 := by
  induction s with
  | atom i =>
    refine ⟨i.high, fun R h => ?_⟩
    rw [E, wOutside, sqTail_zero h, mul_zero]
  | mix θ l r hl hr =>
    obtain ⟨x,hx⟩ := hl
    obtain ⟨y,hy⟩ := hr
    refine ⟨max x y, fun R h => ?_⟩
    rw [E_mix, hx R (lt_of_le_of_lt (le_max_left _ _) h),
      hy R (lt_of_le_of_lt (le_max_right _ _) h), mul_zero, mul_zero, zero_add]

theorem Control.w_sum (h : Control t β s) (hr : 0 < r) (hr' : r ≤ 1)
    (n : ℕ) (hR : r ≤ R) :
    s.E (wOutside R) ≤ 8*((10^20*b^2/(r^8*R^2))*s.E offWeight) +
      s.E (wOutside (2^n*R)) := by
  have hW := h.valid.nonneg offWeight_nonneg
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    have hp := hr.trans_le hR
    have hstep := h.valid.mono (w_step R)
    rw [E_add] at hstep
    have hind := ih (R := 2*R) (by linarith)
    have he : (2:ℝ)^n*(2*R) = 2^(n+1)*R := by ring
    have hav : 8 * ((10^20*b^2/(r^8*(2*R)^2))*s.E offWeight) =
        2 * ((10^20*b^2/(r^8*R^2))*s.E offWeight) := by field_simp; ring
    rw [he, hav] at hind
    have hn : 0 ≤ 10^20*b^2/(r^8*R^2)*s.E offWeight := by positivity
    linarith only [hstep, hind, h.w_band hr hr' hR, hn]

theorem Control.w_high (h : Control t β s) (hr : 0 < r) (hr' : r ≤ 1) :
    s.E (wOutside r) ≤ 10^23 * (b^2/r^10) * Real.sqrt b := by
  obtain ⟨M,hM⟩ := tail_ends s
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/r) (by norm_num : (1:ℝ) < 2)
  have hu := h.w_sum hr hr' n le_rfl
  rw [hM _ ((div_lt_iff₀ hr).mp hn), add_zero,
    show r^8*r^2 = r^10 by ring, mul_div_assoc] at hu
  have h₁ := mul_le_mul_of_nonneg_left h.offWeight_le
    (by positivity : 0 ≤ b^2/r^10)
  linarith only [hu, h₁, mul_nonneg (by positivity : 0 ≤ b^2/r^10) (Real.sqrt_nonneg b)]

end Milton.P4
