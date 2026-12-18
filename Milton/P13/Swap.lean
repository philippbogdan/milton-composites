import Milton.Common.Diagonal

/-!
Swapping two diagonal entries gives a jump that is both an equilibrated
stress and a compatible strain, at different nonzero integral frequencies.
-/

noncomputable section
namespace Milton.P13

open Milton.Bounds Milton.Elastic

private theorem diag_diff {d : ℕ} (x y : X d) (m n : Fin d) :
    (diagV x - diagV y).val (m,n) = if m = n then x m - y m else 0 := by
  rw [← mat_apply, mat_sub, mat_diagV, mat_diagV, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split <;> simp

private theorem stress_swap (x : X 3) (i j : Fin 3) :
    ∃ k : Frequency 3, k ≠ 0 ∧ symbol .minus (frequency (cube 3) k)
      (diagV x - diagV (x ∘ Equiv.swap i j)) := by
  let k : Frequency 3 := fun l => if l = i ∨ l = j then 0 else 1
  have he : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by fin_cases i <;> fin_cases j <;> decide
  refine ⟨k,?_,?_⟩
  · obtain ⟨l,h₁,h₂⟩ := he
    intro h
    have h' := congrFun h l
    simp [k,h₁,h₂] at h'
  · intro m
    simp only [diag_diff, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Function.comp_apply]
    by_cases h : m = i ∨ m = j
    · simp [frequency, cube, k, h]
    · rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2, sub_self, zero_mul]

private def delta (i l : Fin 3) : ℝ := if l = i then 1 else 0

private theorem delta_cross (i m n : Fin 3) (h : m ≠ n) : delta i m * delta i n = 0 := by
  by_cases hi : m = i
  · subst i
    simp [delta, h.symm]
  · simp [delta, hi]

private theorem strain_swap (x : X 3) (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Frequency 3, k ≠ 0 ∧ symbol .plus (frequency (cube 3) k)
      (diagV x - diagV (x ∘ Equiv.swap i j)) := by
  let k : Frequency 3 := fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0)
  let a := fun l => (x i - x j) * (delta i l - delta j l)
  have hk (n) : frequency (cube 3) k n = delta i n + delta j n := by
    simp [frequency,cube,k,delta]
  refine ⟨k,?_,a,fun m n => ?_⟩
  · intro h
    have h' := congrFun h i
    simp [k,hij] at h'
  rw [diag_diff, hk m, hk n]
  calc
    _ = (x i - x j) * (delta i m * delta i n - delta j m * delta j n) := by
      by_cases hmn : m = n
      · subst n
        by_cases hm : m = i
        · subst m; simp [delta,hij]
        by_cases hm' : m = j
        · subst m; simp [delta,hij.symm]
        simp [delta,hm,hm',Equiv.swap_apply_of_ne_of_ne hm hm']
      · rw [ite_eq_right hmn, delta_cross i _ _ hmn, delta_cross j _ _ hmn]
        ring
    _ = _ := by unfold a; ring

theorem swap_symbol (x : X 3) (i j : Fin 3) (hij : i ≠ j) (σ : Sign) :
    ∃ k : Frequency 3, k ≠ 0 ∧ symbol σ (frequency (cube 3) k)
      (diagV x - diagV (x ∘ Equiv.swap i j)) := by
  cases σ
  · exact strain_swap x i j hij
  · exact stress_swap x i j

end Milton.P13
