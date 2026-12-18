import Milton.Defs.Transport
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Milton.P1

open Transport

variable {m : ℕ} {W : Bool → X 2 m → ℝ} {F : X 2 m}

/-- All costs of valid finite labelled gradient trees. -/
def costs (W : Bool → X 2 m → ℝ) (F : X 2 m) : Set ℝ :=
  {z | ∃ (T : Tree 2) (g : T.Leaf → X 2 m),
    T.Valid ∧ T.Compatible F g ∧ z = T.avg (fun x => W (T.label x) (g x))}

theorem cost_leaf (W : Bool → X 2 m → ℝ) (F : X 2 m) (b : Bool) :
    W b F ∈ costs W F :=
  ⟨.leaf b, fun _ => F, trivial, rfl, rfl⟩

theorem costs_nonempty (W : Bool → X 2 m → ℝ) (F : X 2 m) :
    (costs W F).Nonempty := ⟨_, cost_leaf W F false⟩

theorem costs_join {θ x y : ℝ} {n : Fin 2 → ℝ} {a : Fin m → ℝ}
    (hn : (∑ i, n i ^ 2) = 1) (hθ : 0 < θ) (hθ' : θ < 1)
    (hx : x ∈ costs W (F + (1 - θ) • rankOne n a))
    (hy : y ∈ costs W (F - θ • rankOne n a)) :
    θ * x + (1 - θ) * y ∈ costs W F := by
  obtain ⟨l, u, hl, hu, rfl⟩ := hx
  obtain ⟨r, v, hr, hv, rfl⟩ := hy
  refine ⟨.node n θ l r, Sum.elim u v, ⟨hn, hθ, hθ', hl, hr⟩, ?_, rfl⟩
  exact ⟨a, hu, hv⟩

theorem normalize_rankOne (n : Fin 2 → ℝ) (a : Fin m → ℝ) :
    ∃ (N : Fin 2 → ℝ) (b : Fin m → ℝ), (∑ i, N i ^ 2) = 1 ∧
      rankOne n a = rankOne N b := by
  by_cases h : n = 0
  · subst n
    refine ⟨fun i => if i = 0 then 1 else 0, 0, ?_, ?_⟩
    · simp
    · funext j i
      simp [rankOne]
  let s := n 0 ^ 2 + n 1 ^ 2
  have hs : 0 < s := by
    by_cases h₀ : n 0 = 0
    · have h₁ : n 1 ≠ 0 := by
        intro h₁
        apply h
        funext i
        fin_cases i
        · exact h₀
        · exact h₁
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)
  have hne := (Real.sqrt_pos.mpr hs).ne'
  refine ⟨fun i => n i / √s, fun j => √s * a j, ?_, ?_⟩
  · rw [Fin.sum_univ_two, div_pow, div_pow, ← add_div, Real.sq_sqrt hs.le]
    exact div_self hs.ne'
  · funext j i
    change n i * a j = n i / √s * (√s * a j)
    field_simp

/-- The infimum over labelled trees is a rank-one convex minorant.
Normalization permits arbitrary finite normals in the convexity test. -/
def layerInf (W : Bool → X 2 m → ℝ) (F : X 2 m) : ℝ := sInf (costs W F)

theorem layerInf_rank_one (hW : ∀ F, BddBelow (costs W F)) (F : X 2 m)
    (n : Fin 2 → ℝ) (a : Fin m → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    layerInf W F ≤ θ * layerInf W (F + (1 - θ) • rankOne n a) +
      (1 - θ) * layerInf W (F - θ • rankOne n a) := by
  rcases hθ.eq_or_lt with h | h
  · simp [← h]
  rcases hθ'.eq_or_lt with h' | h'
  · simp [h']
  obtain ⟨N, b, hN, hD⟩ := normalize_rankOne n a
  rw [hD]
  apply le_of_forall_pos_le_add
  intro ε hε
  let P := F + (1 - θ) • rankOne N b
  let Q := F - θ • rankOne N b
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt (costs_nonempty W P)
    (show _ < layerInf W P + ε from lt_add_of_pos_right _ hε)
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_csInf_lt (costs_nonempty W Q)
    (show _ < layerInf W Q + ε from lt_add_of_pos_right _ hε)
  refine (csInf_le (hW F) (costs_join hN h h' hx hy)).trans ?_
  calc
    _ ≤ θ * (layerInf W P + ε) + (1 - θ) * (layerInf W Q + ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hx'.le h.le)
        (mul_le_mul_of_nonneg_left hy'.le (sub_nonneg.mpr h'.le))
    _ = _ := by unfold P Q; ring

end Milton.P1
