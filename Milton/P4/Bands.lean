import Milton.P4.Core
import Milton.P4.Counting

/-!
Split the charge for a reversed band at bR = δ²⁰. Capping the
increment at twice this threshold makes the moderate cost telescope.
-/
noncomputable section
namespace Milton.P4

open Matrix Sample Label
open scoped Matrix.Norms.Frobenius

variable {b t β δ R : ℝ} {s : Sample (Label b)}

def clipped (b δ R : ℝ) := min (b*R) (2*δ^20)

theorem clipped_step (hb : 0 < b) (δ : ℝ) (hR : 0 < R) :
    clipped b δ R ≤ clipped b δ (2*R) := by
  unfold clipped
  exact min_le_min (by nlinarith) le_rfl

theorem clipped_inc (hb : 0 < b) (hR : 0 < R) (hx : b*R ≤ δ^20) :
    clipped b δ (2*R) - clipped b δ R = b*R := by
  unfold clipped
  rw [min_eq_left (by linarith : b*(2*R) ≤ 2*δ^20),
    min_eq_left (by linarith [mul_pos hb hR] : b*R ≤ 2*δ^20)]
  ring

theorem band_margin (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ < 1/10^7)
    (h : b ≤ δ^1000) (hR : δ ≤ R) :
    1000*Real.sqrt b < margin δ R := by
  have hs := sqrt_cube hb hδ (by linarith) h
  unfold margin
  linarith only [hs, mul_le_mul_of_nonneg_left hR hδ.le,
    mul_lt_mul_of_pos_right hδ' (sq_pos_of_pos hδ), sq_pos_of_pos hδ]

theorem large_margin (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ < 1/10^7)
    (hx : δ^20 ≤ b*R) : 2*δ^22/b ≤ margin δ R := by
  rw [div_le_iff₀ hb, margin]
  linarith only [mul_le_mul_of_nonneg_left hx hδ.le,
    mul_lt_mul_of_pos_right hδ' (pow_pos hδ 21), pow_pos hδ 21]

set_option maxRecDepth 4096 in
theorem Control.band (h : Control t β s)
    (hδ : 0 < δ) (hδ' : δ < 1/10^7) (hb : b ≤ δ^1000) (hR : δ ≤ R) :
    s.E (yBand t δ R) ≤
      10^65 * ((clipped b δ (2*R) - clipped b δ R) / δ^13 + Real.sqrt b/δ^230) := by
  have hδ₁ : δ ≤ 1 := by linarith
  have hp := hδ.trans_le hR
  have hs := band_margin h.hb hδ hδ' hb hR
  rcases le_total (b*R) (δ^20) with hx|hx
  · rw [clipped_inc h.hb hp hx]
    apply (h.moderate_band h.hb h.hb' h.ht h.errorWeight_le h.d_one hδ hδ₁ hp hs).trans
    have hu : Real.sqrt b/δ^10 ≤ Real.sqrt b/δ^230 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg b) (pow_pos hδ 230)
        (pow_le_pow_of_le_one hδ.le hδ₁ (by decide))
    have h₀ := h.hb
    exact mul_le_mul (by norm_num) (add_le_add le_rfl hu) (by positivity) (by positivity)
  have hu := h.large_band hδ hδ₁ hp hs (pow_pos hδ 22)
    (pow_le_one₀ hδ.le hδ₁) (large_margin h.hb hδ hδ' hx)
  rw [← pow_mul, ← pow_add] at hu
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_add_of_nonneg_left
    (div_nonneg (sub_nonneg.mpr (clipped_step h.hb δ hp)) (pow_pos hδ 13).le)

/-- At scale R retain only labels still capable of violating the
desired relative-area bound. -/
def unresolved (t δ R : ℝ) (i : Label b) : ℝ :=
  mark (i.χ = 1 ∧ R ≤ ‖Y t i‖ ∧ area (Y t i) ≤ -δ * ‖Y t i‖^2) (‖Y t i‖^2)

theorem unresolved_nonneg (t δ R : ℝ) (i : Label b) : 0 ≤ unresolved t δ R i :=
  mark_nonneg _ (sq_nonneg _)

theorem initial_band (t : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i : Label b) :
    badArea t i ≤ δ * (1 + i.χ*‖Y t i‖^2) + unresolved t δ δ i := by
  have hn := unresolved_nonneg t δ δ i
  by_cases hc : i.χ = 0
  · rw [badArea, hc, zero_mul, zero_mul]
    positivity
  have hc' : i.χ = 1 := by unfold χ at *; split at hc <;> simp_all
  rw [badArea, hc', one_mul, one_mul]
  apply max_le (by positivity)
  rcases lt_or_ge ‖Y t i‖ δ with hx|hx
  · linarith only [neg_area_le (Y t i), pow_le_pow_left₀ (norm_nonneg _) hx.le 2,
      mul_le_mul_of_nonneg_left hδ' hδ.le, hn, mul_nonneg hδ.le (sq_nonneg ‖Y t i‖)]
  by_cases ha : area (Y t i) ≤ -δ * ‖Y t i‖^2
  · unfold unresolved
    rw [mark_eq (And.intro hc' (And.intro hx ha))]
    exact (neg_area_le (Y t i)).trans (le_add_of_nonneg_left (by positivity))
  linarith

theorem unresolved_step (t : ℝ) (hδ : 0 < δ) (hR : 0 < R) (i : Label b) :
    unresolved t δ R i ≤ yBand t δ R i + unresolved t δ (2*R) i := by
  have hn := unresolved_nonneg t δ (2*R) i
  have hg : 0 ≤ yBand t δ R i := mark_nonneg _ (sq_nonneg _)
  apply mark_le (add_nonneg hg hn)
  rintro ⟨hc,hx,ha⟩
  rcases le_total ‖Y t i‖ (2*R) with hu|hu
  · have he : area (Y t i) ≤ -δ*R^2 :=
      ha.trans (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hR.le hx 2) (by linarith))
    rw [yBand, mark_eq (show yLabel t δ R i from ⟨hc,hx,hu,he⟩)]
    exact le_add_of_nonneg_right hn
  rw [unresolved, mark_eq (And.intro hc (And.intro hu ha))]
  exact le_add_of_nonneg_left hg

theorem unresolved_end (t δ : ℝ) (hx : 2*tailScale b ≤ R) (i : Label b) :
    unresolved t δ R i ≤ yTail t i := by
  apply mark_le (mul_nonneg i.χ_nonneg (sqTail_nonneg _ _))
  rintro ⟨hc,hu,_⟩
  rw [hc, one_mul, sqTail_sq (hx.trans hu)]

theorem Control.band_sum (h : Control t β s)
    (hδ : 0 < δ) (hδ' : δ < 1/10^7) (hb : b ≤ δ^1000) (n : ℕ) :
    s.E (unresolved t δ δ) ≤ s.E (unresolved t δ (2^n*δ)) +
      10^65 * ((clipped b δ (2^n*δ)-clipped b δ δ) / δ^13 +
        n * (Real.sqrt b / δ^230)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hR : δ ≤ 2^n*δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))
    have hu := h.valid.mono (unresolved_step t hδ (hδ.trans_le hR))
    rw [E_add] at hu
    rw [pow_succ', mul_assoc, Nat.cast_succ]
    have hx := h.band hδ hδ' hb hR
    simp only [div_eq_mul_inv] at ih hx ⊢
    linarith only [ih, hu, hx]

end Milton.P4
