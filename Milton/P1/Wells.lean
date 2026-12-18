import Milton.P2.Phase
import Mathlib.Tactic.FieldSimp

/-!
The second pair of columns is a rotated flux. Thus the bilinear pairing
with the first pair is the sum of two determinants. This pairing is affine
on a common rank-one segment and its integral is unchanged by compatible
periodic fluctuations.
-/

noncomputable section
namespace Milton.P1

open Milton.Transport Milton.Planar

def fst (F : X 2 4) : X 2 2 := fun j => F (![0, 1] j)
def snd (F : X 2 4) : X 2 2 := fun j => F (![2, 3] j)

def pair (E Y : X 2 2) : X 2 4 := ![E 0, E 1, Y 0, Y 1]

theorem pair_fst_snd (F : X 2 4) : pair (fst F) (snd F) = F := by
  funext j
  fin_cases j <;> rfl

def tau (i : Bool) : ℝ := if i then t else 0

theorem det_pos (i : Bool) : 0 < 1 - tau i ^ 2 := by
  cases i <;> norm_num [tau, t]

/-- Complementary energy, written on the quarter turn of the flux. -/
def dual (M : ℝ) (i : Bool) (Y : X 2 2) : ℝ :=
  ((Y 0 0)^2 + (Y 1 1)^2) / M +
    ((Y 0 1)^2 + (Y 1 0)^2 + 2 * tau i * Y 0 1 * Y 1 0) / (1 - tau i ^ 2)

def law (M : ℝ) (i : Bool) (F : X 2 4) : ℝ :=
  phase M i (fst F) + dual M i (snd F)

def omega (E Y : X 2 2) : ℝ :=
  E 0 0 * Y 0 1 - E 0 1 * Y 0 0 + E 1 0 * Y 1 1 - E 1 1 * Y 1 0

/-- Young's inequality for the paired blocks. Equality in the two
active squares means that Y is the quarter turn of the active flux. -/
theorem complementary {M : ℝ} (hM : 1 ≤ M) (i : Bool) (E Y : X 2 2) :
    2 * omega E Y ≤ phase M i E + dual M i Y := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hd := det_pos i
  have he : (if i then 2 * t * E 0 0 * E 1 1 else 0) =
      2 * tau i * E 0 0 * E 1 1 := by cases i <;> simp [tau]
  apply sub_nonneg.mp
  calc
    (0:ℝ) ≤
       (M * E 0 1 + Y 0 0)^2 / M + (M * E 1 0 - Y 1 1)^2 / M +
       (E 0 0 + tau i * E 1 1 - Y 0 1)^2 +
       ((1 - tau i ^ 2) * E 1 1 + tau i * Y 0 1 + Y 1 0)^2 / (1 - tau i ^ 2) :=
        add_nonneg (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hp.le)
          (div_nonneg (sq_nonneg _) hp.le)) (sq_nonneg _))
          (div_nonneg (sq_nonneg _) hd.le)
    _ = _ := by
      rw [phase, he, dual, omega]
      field_simp
      ring

theorem dual_nonneg {M : ℝ} (hM : 1 ≤ M) (i : Bool) (Y : X 2 2) :
    0 ≤ dual M i Y := by
  simpa [omega, phase] using complementary hM i 0 Y

theorem dual_pos {M : ℝ} (hM : 1 ≤ M) (i : Bool) (Y : X 2 2) (hY : Y ≠ 0) :
    0 < dual M i Y := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hd := det_pos i
  have h_active : (Y 0 1)^2 + (Y 1 0)^2 + 2 * tau i * Y 0 1 * Y 1 0 =
      (Y 0 1 + tau i * Y 1 0)^2 + (1 - tau i ^ 2) * (Y 1 0)^2 := by ring
  by_contra! h
  rw [dual, h_active] at h
  have ha := mul_nonneg hd.le (sq_nonneg (Y 1 0))
  have hc := add_nonneg (sq_nonneg (Y 0 1 + tau i * Y 1 0)) ha
  have hp₀ := add_nonneg (sq_nonneg (Y 0 0)) (sq_nonneg (Y 1 1))
  have hp₁ : (Y 0 0)^2 + (Y 1 1)^2 ≤ 0 :=
    by
      by_contra! h₁
      exact (not_lt_of_ge h) (add_pos_of_pos_of_nonneg (div_pos h₁ hp) (div_nonneg hc hd.le))
  have hc₁ : (Y 0 1 + tau i * Y 1 0)^2 + (1 - tau i ^ 2) * (Y 1 0)^2 ≤ 0 :=
    by
      by_contra! h₁
      exact (not_lt_of_ge h) (add_pos_of_nonneg_of_pos (div_nonneg hp₀ hp.le) (div_pos h₁ hd))
  have hy : Y 1 0 = 0 := by
    by_contra hy
    exact (not_lt_of_ge hc₁) (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hd (sq_pos_of_ne_zero hy)))
  rw [hy] at hc₁
  apply hY
  funext j l
  fin_cases j <;> fin_cases l <;> change _ = (0 : ℝ) <;>
    norm_num <;> nlinarith only [hy, hc₁, hp₁, sq_nonneg (Y 0 0), sq_nonneg (Y 1 1)]

def lawMap (M : ℝ) (i : Bool) : X 2 4 →ₗ[ℝ] X 2 4 where
  toFun F :=
    ![![F 0 0 + tau i * F 1 1, M * F 0 1],
      ![M * F 1 0, F 1 1 + tau i * F 0 0],
      ![F 2 0 / M, (F 2 1 + tau i * F 3 0) / (1 - tau i ^ 2)],
      ![(F 3 0 + tau i * F 2 1) / (1 - tau i ^ 2), F 3 1 / M]]
  map_add' F H := by
    funext j l
    fin_cases j <;> fin_cases l <;> simp <;> ring
  map_smul' c F := by
    funext j l
    fin_cases j <;> fin_cases l <;> simp <;> ring

theorem law_nonneg {M : ℝ} (hM : 1 ≤ M) (i : Bool) (F : X 2 4) :
    0 ≤ law M i F := add_nonneg (phase_nonneg hM i _) (dual_nonneg hM i _)

theorem law_PD {M : ℝ} (hM : 1 ≤ M) (i : Bool) : PD (law M i) := by
  refine ⟨⟨lawMap M i, ?_, ?_⟩, ?_⟩
  · intro F H
    simp [dot, Fin.sum_univ_four, Fin.sum_univ_two, lawMap]
    ring
  · intro F
    cases i <;> simp [law, phase, dual, fst, snd, dot, Fin.sum_univ_four,
      Fin.sum_univ_two, lawMap, tau] <;> ring
  · intro F hF
    by_cases h : fst F = 0
    · have hs : snd F ≠ 0 := by
        intro hs
        apply hF
        rw [← pair_fst_snd F, h, hs]
        funext j
        fin_cases j <;> rfl
      exact add_pos_of_nonneg_of_pos (phase_nonneg hM i _) (dual_pos hM i _ hs)
    · exact add_pos_of_pos_of_nonneg ((phase_PD hM i).2 _ h) (dual_nonneg hM i _)

end Milton.P1
