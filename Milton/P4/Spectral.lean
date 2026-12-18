import Milton.P4.ComplexMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
The norm product for a monic characteristic polynomial is all we
need from continuity of roots. Labeling the roots can be arbitrary.
-/
noncomputable section
namespace Milton.P4

open Matrix Polynomial
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {L : ℝ} {F : ℂ → ℂ}

def Factors (n : ℕ) (L : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ a : Fin n → ℂ, ∀ z, ‖F z‖ = L * ∏ i, ‖z-a i‖

theorem prod_lower {a : Fin n → ℂ} {z : ℂ} {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ i, d ≤ ‖z-a i‖) : d^n ≤ ∏ i, ‖z-a i‖ := by
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin n => d)
    (fun _ _ => hd) (fun i _ => h i))

theorem factor_zero {a : Fin n → ℂ} (h : ∀ z, ‖F z‖ = L * ∏ i, ‖z-a i‖) (i : Fin n) :
    F (a i) = 0 := by
  apply norm_eq_zero.mp
  rw [h, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]

theorem Factors.near (h : Factors n L F) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    {z : ℂ} (hz : ‖F z‖ < L * d^n) : ∃ w, F w = 0 ∧ ‖z-w‖ < d := by
  obtain ⟨a, ha⟩ := h
  by_contra! hn
  apply hz.not_ge
  rw [ha]
  exact mul_le_mul_of_nonneg_left (prod_lower hd fun i => hn _ (factor_zero ha i)) hL

theorem monic_factors (p : ℂ[X]) (hm : p.Monic) :
    Factors p.natDegree 1 (fun z => eval z p) := by
  let a := p.roots.toList
  have hd : p.natDegree = a.length := by
    rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
    simp [a]
  rw [hd]
  refine ⟨a.get, fun z => ?_⟩
  change ‖eval z p‖ = _
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm, ← Multiset.prod_map_toList,
    one_mul, ← norm_prod]
  congr 1
  rw [← List.prod_ofFn]
  change (List.map _ a).prod = _
  conv_lhs => rw [← List.ofFn_get a, List.map_ofFn]
  rfl

theorem matrix_factors {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Factors (Fintype.card ι) 1 (fun z => (z • (1:Matrix ι ι ℂ) - A).det) := by
  have hs (z : ℂ) : Matrix.scalar ι z = z • (1:Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  simpa only [Matrix.charpoly_natDegree_eq_dim, Matrix.eval_charpoly, hs] using
    monic_factors A.charpoly A.charpoly_monic

def shiftDet (A : CMat) (z : ℂ) : ℂ := (z • (1:CMat) + A).det

theorem shift_factors (A : CMat) : Factors 3 1 (shiftDet A) := by
  unfold shiftDet
  simpa only [Fintype.card_fin, sub_neg_eq_add] using matrix_factors (-A)

end Milton.P4
