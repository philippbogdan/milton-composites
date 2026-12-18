import Milton.P8.CubicalFacts
import Milton.P8.Filling
import Milton.Common.Miranda

/-! Response continuity for a fixed finite list of compact inserts.
The center and side of each supporting box may move. Each side is
positive, and the boxes stay in the same exterior cell. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
variable {d : ℕ}

def Moving (p : Phase) (D : Tensor d) : Prop :=
  ∀ {α : Type} [MetricSpace α] {J : Type} [Fintype J]
    (c : Cell d) (q : α → J → Patch c.lattice) (U : J → Set (X d))
    (C : α → Cell d) (W : α → Tensor d),
    (∀ j, Continuous (fun x => (q x j).base)) →
    (∀ j, Continuous (fun x => (q x j).side)) →
    (∀ x j, (q x j).region ⊆ c.solid) →
    (∀ x, Pairwise (fun i j => Disjoint (q x i).region (q x j).region)) →
    (∀ j, Cubical (U j)) →
    (∀ x, Filling c (q x) U (C x)) →
    (∀ x, response (C x) p D (W x)) →
    ∀ F, Continuous (fun x => quad (W x) F)

theorem continuous_frac {α : Type} [TopologicalSpace α] {J : Type} [Fintype J]
    {c : Cell d} {q : α → J → Patch c.lattice} {U : J → Set (X d)}
    {C : α → Cell d} (hq : ∀ j, Continuous (fun x => (q x j).side))
    (h : ∀ x, Filling c (q x) U (C x)) :
    Continuous (fun x => (C x).frac) := by
  simp only [fun x => (h x).frac,Patch.share_eq]
  exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
    (((hq j).pow d).div_const _).mul continuous_const)

namespace Tune
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem match_measurements {f g : (ι → ℝ) → ι → ℝ} {t δ : ℝ}
    (ht : 0 < t) (hδ : δ = 1 / (16 * (Fintype.card ι : ℝ))) (hc : Continuous f)
    (he : ∀ x i, |f x i - t * g x i| ≤ 4 * (t*δ))
    (hl : ∀ x i, x i = -1 → (Fintype.card ι : ℝ) * g x i < -1/2)
    (hu : ∀ x i, x i = 1 → 1/2 < (Fintype.card ι : ℝ) * g x i) :
    ∃ x, ∀ i, f x i = 0 := by
  let r := (Fintype.card ι : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have hδ' : r * δ = 1/16 := by
    change δ = 1 / (16 * r) at hδ
    rw [hδ]
    field_simp
  have hr' := congrArg (· * t) hδ'
  obtain ⟨x,_,hx⟩ := Miranda.intermediate (f := f) hc.continuousOn
    (fun x _ i hi => by
      apply le_of_mul_le_mul_left _ hr
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (he x i)).2 hr.le
      have h₂ := mul_lt_mul_of_pos_right (hl x i hi) ht
      change r * g x i * t < _ at h₂
      linarith only [h₁,h₂,hr',ht])
    (fun x _ i hi => by
      apply le_of_mul_le_mul_left _ hr
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (he x i)).1 hr.le
      have h₂ := mul_lt_mul_of_pos_right (hu x i hi) ht
      change _ < r * g x i * t at h₂
      linarith only [h₁,h₂,hr',ht])
  exact ⟨x,fun i => congrFun hx i⟩

end Tune
end Milton.P8
