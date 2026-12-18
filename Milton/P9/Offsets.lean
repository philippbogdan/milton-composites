import Milton.P9.Chamber

/-!
# Number and spacing of the protected columns

Assign distinct positive displacements to each family and its two
directions. Each displacement has an opposite companion. Choose the
width after the offsets. Neither choice depends on the tile count M.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic

abbrev MainSlot (d M : ℕ) := Bool × (Σ i : Fin d, FaceTile M i × Bool)
abbrev SpokeSlot (d : ℕ) := Fin d × Option (Fin d)
abbrev Slot (d M : ℕ) := MainSlot d M ⊕ SpokeSlot d

theorem slot_count (d : ℕ) (κ : Type) [Fintype κ] :
    ∃ A : ℕ, ∀ M : ℕ, Fintype.card ((κ × Slot d M) × Bool) ≤ A * (M^(d-1)+1) := by
  refine ⟨2*Fintype.card κ * (4*d+d*(d+1)),fun M => ?_⟩
  have h (i : Fin d) : Fintype.card (FaceTile M i) = M^(d-1) := by
    unfold FaceTile
    rw [Fintype.card_fun,Fintype.card_fin]
    simp
  simp only [Slot,MainSlot,SpokeSlot,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_sigma,Fintype.card_bool,Fintype.card_fin,h,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]
  apply (Nat.le_add_right _ (2*Fintype.card κ * (4*d+d*(d+1)*M^(d-1)))).trans
  exact le_of_eq (by ring)

namespace Offset

theorem directions {d : ℕ} (hd : 3 ≤ d) :
    ∃ t s : Fin d → Fin d, (∀ i, t i ≠ i) ∧ (∀ i, s i ≠ i) ∧ ∀ i, s i ≠ t i := by
  cases d with
  | zero => omega
  | succ n =>
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    exact ⟨fun i => i.succAbove a,fun i => i.succAbove b,
      fun i => i.succAbove_ne a,fun i => i.succAbove_ne b,
      fun i he => (show b ≠ a from by intro h; have := congrArg Fin.val h; simp [a,b] at this)
        (Fin.succAbove_right_inj.mp he)⟩

variable {κ : Type} [Fintype κ]

def rank (p : κ × Bool) : ℝ := ((Fintype.equivFin (κ × Bool) p).val : ℝ) + 1

theorem rank_min (p : κ × Bool) : 1 ≤ rank p :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem rank_max (p : κ × Bool) : rank p ≤ (Fintype.card (κ × Bool) : ℝ) := by
  unfold rank
  exact_mod_cast (Fintype.equivFin (κ × Bool) p).isLt

theorem rank_gap {p q : κ × Bool} (h : p ≠ q) : 1 ≤ |rank p - rank q| := by
  let e := Fintype.equivFin (κ × Bool)
  have hne : e p ≠ e q := fun he => h (e.injective he)
  change 1 ≤ |((e p).val : ℝ) + 1 - ((e q).val + 1)|
  rcases lt_or_gt_of_ne hne with hl|hl
  · apply le_trans _ (neg_le_abs _)
    have hc : ((e p).val : ℝ) + 1 ≤ (e q).val := by
      exact_mod_cast (show (e p).val + 1 ≤ (e q).val from hl)
    linarith
  · apply le_trans _ (le_abs_self _)
    have hc : ((e q).val : ℝ) + 1 ≤ (e p).val := by
      exact_mod_cast (show (e q).val + 1 ≤ (e p).val from hl)
    linarith

def raw (j : κ × Bool × Bool) : ℝ :=
  if j.2.2 then -rank (j.1,j.2.1) else rank (j.1,j.2.1)

theorem raw_max (j : κ × Bool × Bool) : |raw j| ≤ (Fintype.card (κ × Bool) : ℝ) := by
  have h := rank_min (j.1,j.2.1)
  unfold raw
  split <;> rw [abs_le] <;> constructor <;> linarith [rank_max (j.1,j.2.1)]

theorem raw_gap {j k : κ × Bool × Bool} (h : j ≠ k) : 1 ≤ |raw j - raw k| := by
  rcases j with ⟨j,a,_|_⟩ <;> rcases k with ⟨k,b,_|_⟩ <;> simp [raw] at h ⊢
  · exact rank_gap (by simpa using h)
  · apply le_trans _ (le_abs_self _)
    linarith [rank_min (j,a),rank_min (k,b)]
  · apply le_trans _ (neg_le_abs _)
    linarith [rank_min (j,a),rank_min (k,b)]
  · rw [neg_add_eq_sub,abs_sub_comm]
    exact rank_gap (by simpa using h)

end Offset

open Offset in
theorem offsets {d : ℕ} (hd : 3 ≤ d) (κ : Type) [Fintype κ] {B : ℝ} (hB : 1 ≤ B) :
    ∃ (t s : Fin d → Fin d) (u : κ × Bool × Bool → ℝ) (w : ℝ),
      (∀ i, t i ≠ i) ∧ (∀ i, s i ≠ i) ∧ (∀ i, s i ≠ t i) ∧
      (∀ k a, u (k,a,false) + u (k,a,true) = 0) ∧
      (∀ j, |u j| ≤ 1/8) ∧ 0 < w ∧ w < 1/64 ∧ (6*B+1)*w < 1/32 ∧
      ∀ j k, j ≠ k → 4*((6*B+1)*w) < |u j - u k| := by
  obtain ⟨t,s,ht,hs,hst⟩ := directions hd
  let D := 8*((Fintype.card (κ × Bool) : ℝ)+1)
  have hD : 8 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (κ × Bool))]
  have hp : 0 < D := by linarith
  have hb : 0 < 6*B+1 := by linarith
  let w := 1 / D / (8*(6*B+1))
  have he : (6*B+1)*w = (1/D)/8 := by unfold w; field_simp
  have hw : 0 < w := by unfold w; positivity
  have hr : 1/D ≤ 1/8 := by gcongr
  refine ⟨t,s,fun j => raw j / D,w,ht,hs,hst,?_,?_,hw,?_,?_,?_⟩
  · intro k a
    simp [raw,neg_div]
  · intro j
    rw [abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    unfold D
    linarith [raw_max j]
  · nlinarith
  · rw [he]
    linarith
  · intro j k hjk
    rw [he,← sub_div,abs_div,abs_of_pos hp]
    exact lt_of_lt_of_le (by linarith [one_div_pos.mpr hp] : 4*(1/D/8) < 1/D)
      (div_le_div_of_nonneg_right (raw_gap hjk) hp.le)

end Milton.P9
