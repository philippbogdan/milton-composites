import Milton.P7.Helicity

/-!
# Sharp benchmark bound in the full tensor closure

The circular inequality is continuous in the effective tensor at a fixed
load. In the limit choose a nonzero load annihilating one circular mean.
The loss gap for this load splits into three nonnegative quantities.
Bilinear reciprocity then supplies a nonzero real direction.
-/

noncomputable section
namespace Milton.P7

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Polar

theorem continuous_deficit (e : Load) : Continuous (fun Z : Tensor => deficit e (act Z e)) := by
  simp only [deficit, B, a, v, act, circ, normSq_apply]
  fun_prop

theorem choose_load (Z : Tensor) :
    ∃ e : Load, e ≠ 0 ∧ a I e (act Z e) = 0 := by
  let x : Load := ![1, 0]
  let y : Load := ![0, 1]
  let m := a I x (act Z x)
  let n := a I y (act Z y)
  by_cases h : m = 0
  · exact ⟨x, fun hx => one_ne_zero (congrFun hx 0 : (1:ℂ) = 0), h⟩
  refine ⟨![n, -m], ?_, ?_⟩
  · intro he
    exact h (neg_eq_zero.mp (congrFun he 1 : -m = 0))
  · simp [n, m, a, x, y, act, circ]
    ring

def gap (e j : ℂ) := 4 * normSq e - (conj e * j).im

theorem circular_split (e j : Load) :
    2 * (gap (e 0) (j 0) + gap (e 1) (j 1)) =
      gap (circ (-I) e) (circ (-I) j) + gap (circ I e) (circ I j) := by
  norm_num [gap, circ, normSq_apply]
  ring

theorem circ_e (s : ℂ) (e j : Load) : circ s e = a s e j - v s e j := by
  unfold a v
  ring

theorem circ_j (s : ℂ) (e j : Load) : circ s j = host * (a s e j + v s e j) := by
  unfold a v
  field_simp [host_ne]
  ring

theorem squares (α z w : ℂ) :
    gap (α - z) (host * (α + z)) + gap (-w) (host * w) =
      39/5 * normSq (z - (7 + 4*I)/13 * α) +
      14/5 * ((conj z * α).re / 7 - (conj z * α).im - normSq z) +
      5 * normSq w := by
  norm_num [gap, host, normSq_apply]
  ring

private theorem complex_gap {e j : Load} (h : 0 ≤ deficit e j) (hβ : a I e j = 0) :
    0 ≤ gap (e 0) (j 0) + gap (e 1) (j 1) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
  rw [circular_split, circ_e (-I) e j, circ_j (-I) e j, circ_e I e j, circ_j I e j, hβ,
    zero_sub, zero_add, squares]
  rw [deficit, B, hβ, map_zero, zero_mul, sub_zero] at h
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (normSq_nonneg _))
    (mul_nonneg (by norm_num) h)) (mul_nonneg (by norm_num) (normSq_nonneg _))

def directionalGap (Z : Tensor) (x : Fin 2 → ℝ) : ℝ :=
  4 * (x 0 ^ 2 + x 1 ^ 2) - losses Z x

theorem real_split {Z : Tensor} (hz : Z 0 1 = Z 1 0) (e : Load) :
    gap (e 0) (act Z e 0) + gap (e 1) (act Z e 1) =
      directionalGap Z (fun i => (e i).re) + directionalGap Z (fun i => (e i).im) := by
  norm_num [gap, act, losses, directionalGap, hz, normSq_apply]
  ring

/-- The comparison is in a real direction, even though we first choose
a load satisfying a complex linear equation. -/
theorem real_direction {Z : Tensor} (hz : Z 0 1 = Z 1 0)
    (hd : ∀ e, 0 ≤ deficit e (act Z e)) :
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ losses Z x ≤ 4 * (x 0^2 + x 1^2) := by
  obtain ⟨e, he, hβ⟩ := choose_load Z
  have h := complex_gap (hd e) hβ
  rw [real_split hz] at h
  by_contra! hneg
  have hle (x : Fin 2 → ℝ) : directionalGap Z x ≤ 0 := by
    by_cases hx : x = 0
    · simp [hx, directionalGap, losses]
    exact sub_nonpos.mpr (hneg x hx).le
  have hstrict (x : Fin 2 → ℝ) (hx : x ≠ 0) : directionalGap Z x < 0 :=
    sub_neg.mpr (hneg x hx)
  let x := fun i => (e i).re
  let y := fun i => (e i).im
  change 0 ≤ directionalGap Z x + directionalGap Z y at h
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      apply he
      funext i
      exact Complex.ext (congrFun hx i) (congrFun hy i)
    exact h.not_gt (add_neg_of_nonpos_of_neg (hle x) (hstrict y hy))
  · exact h.not_gt (add_neg_of_neg_of_nonpos (hstrict x hx) (hle y))

end Polar

theorem optimality : sharpBound := by
  intro Z hZ
  apply Polar.real_direction
  · apply closure_minimal (t := {M : Tensor | M 0 1 = M 1 0}) _
      (isClosed_eq (by fun_prop) (by fun_prop)) hZ
    rintro M ⟨L, S, _, _, hm⟩
    exact hm.symmetric
  · intro e
    apply closure_minimal (t := {M : Tensor | 0 ≤ Polar.deficit e (act M e)}) _
      (isClosed_le continuous_const (Polar.continuous_deficit e)) hZ
    rintro M ⟨L, S, hs, hf, hm⟩
    obtain ⟨⟨E, J, he⟩, hj⟩ := hm e
    have hd := Polar.deficit_nonneg hs hf he
    rw [hj E J he] at hd
    exact hd

theorem benchmark_loss (x : Fin 2 → ℝ) :
    losses (scalar (4 * Complex.I)) x = 4 * (x 0^2 + x 1^2) := by
  norm_num [losses, scalar]
  ring

end Milton.P7
