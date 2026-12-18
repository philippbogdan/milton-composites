import Milton.Defs.P6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
At a join the tangential electric field and the normal current are
continuous. Their averages determine the fields on its two sides uniquely.
The resulting current is precisely the one given by `eval`.
-/
noncomputable section
namespace Milton.P6

open Tree

private theorem arith_self (θ : ℝ) (a : ℂ) : arith θ a a = a := by
  unfold arith
  ring

/-- Solve the ideal transmission equations at one interface for every load. -/
theorem transmission {i : Fin 3} {θ : ℝ} {U V : Tree} {z : ℂ}
    (hs : Safe (layer i θ U V) z) (e : Fin 3 → ℂ) :
    ∃ eU eV : Fin 3 → ℂ,
      (∀ k, arith θ (eU k) (eV k) = e k) ∧
      (∀ k, k ≠ i → eU k = eV k) ∧
      eval U z i * eU i = eval V z i * eV i ∧
      ∀ k, arith θ (eval U z k * eU k) (eval V z k * eV k) =
        eval (layer i θ U V) z k * e k := by
  have hd : denom θ (eval U z i) (eval V z i) ≠ 0 := hs.2.2
  let normal (a : ℂ) (k : Fin 3) :=
    if k = i then a * e i / denom θ (eval U z i) (eval V z i) else e k
  refine ⟨normal (eval V z i), normal (eval U z i), ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      simp only [normal, ite_true, arith]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
      unfold denom
      ring
    · simp [normal, hk, arith_self]
  · exact fun k hk => by simp [normal, hk]
  · simp only [normal, ite_true]
    ring
  · intro k
    rw [eval]
    by_cases hk : k = i
    · subst k
      simp only [normal, ite_true, arith, harm]
      ring
    · simp only [normal, ite_eq_right hk, arith]
      ring

/-- Uniqueness only uses the three input constraints. It does not assume
the claimed average current. -/
theorem transmission_unique {i : Fin 3} {θ : ℝ} {U V : Tree} {z : ℂ}
    (hs : Safe (layer i θ U V) z) {e a b a' b' : Fin 3 → ℂ}
    (hm : ∀ k, arith θ (a k) (b k) = e k)
    (ht : ∀ k, k ≠ i → a k = b k)
    (hn : eval U z i * a i = eval V z i * b i)
    (hm' : ∀ k, arith θ (a' k) (b' k) = e k)
    (ht' : ∀ k, k ≠ i → a' k = b' k)
    (hn' : eval U z i * a' i = eval V z i * b' i) :
    a = a' ∧ b = b' := by
  have h (k : Fin 3) : a k = a' k ∧ b k = b' k := by
    have hav := (hm k).trans (hm' k).symm
    by_cases hk : k = i
    · subst k
      have hd : denom θ (eval U z i) (eval V z i) ≠ 0 := hs.2.2
      unfold arith at hav
      constructor
      · apply mul_left_cancel₀ hd
        unfold denom
        linear_combination eval V z i * hav + (1 - (θ : ℂ)) * (hn - hn')
      · apply mul_left_cancel₀ hd
        unfold denom
        linear_combination eval U z i * hav - (θ : ℂ) * (hn - hn')
    · rw [ht k hk, ht' k hk, arith_self, arith_self] at hav
      exact ⟨(ht k hk).trans (hav.trans (ht' k hk).symm), hav⟩
  exact ⟨funext fun k => (h k).1, funext fun k => (h k).2⟩

end Milton.P6
