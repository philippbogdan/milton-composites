import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Carathéodory's theorem gives a finite union of compact parameter spaces
for the convex hull. The representation also covers an empty set.
-/

namespace Milton
open Set

/-- In finite dimension a compact set has compact convex hull. -/
theorem compact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let weights (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have compact_weights (n : ℕ) : IsCompact (weights n) := by
    have hb : IsCompact {w : Fin n → ℝ | ∀ i, w i ∈ Icc (0 : ℝ) 1} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    apply hb.of_isClosed_subset
    · unfold weights
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · rintro w ⟨hw, hw₁⟩ i
      exact ⟨hw i, (Finset.single_le_sum (fun j _ => hw j)
        (Finset.mem_univ i)).trans_eq hw₁⟩
  let params (n : ℕ) := weights n ×ˢ {z : Fin n → E | ∀ i, z i ∈ s}
  let value (n : ℕ) (p : (Fin n → ℝ) × (Fin n → E)) :=
    ∑ i, p.1 i • p.2 i
  have describe : convexHull ℝ s =
      ⋃ n ∈ Iic (Module.finrank ℝ E + 1), value n '' params n := by
    ext x
    constructor
    · intro h
      obtain ⟨ι, inst, z, w, hz, hzi, hw, hw₁, hx⟩ :=
        eq_pos_convex_span_of_mem_convexHull h
      have hc : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hzi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion₂.mpr ⟨Fintype.card ι, hc, (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hw₁⟩,
          fun i => hz (mem_range_self (e i))⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hx
    · intro h
      obtain ⟨n, _, ⟨w, z⟩, ⟨⟨hw, hw₁⟩, hz⟩, rfl⟩ := mem_iUnion₂.mp h
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) hw₁
        (fun i _ => subset_convexHull ℝ s (hz i))
  rw [describe]
  apply (finite_Iic _).isCompact_biUnion
  intro n _
  have hc : IsCompact (params n) :=
    (compact_weights n).prod (isCompact_pi_infinite fun _ => hs)
  exact hc.image (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd))

end Milton
