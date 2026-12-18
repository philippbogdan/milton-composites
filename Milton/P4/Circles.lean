import Milton.P4.Disk

/-!
Four concentric circles suffice in dimension three. For each label,
one of them stays at a prescribed distance from the three roots.
-/
noncomputable section
namespace Milton.P4

open scoped Classical

def radius (r d : ℝ) (i : Fin 4) : ℝ := r - 2*(i.val:ℝ)*d

theorem radius_le (r : ℝ) {d : ℝ} (hd : 0 < d) (i : Fin 4) : radius r d i ≤ r :=
  sub_le_self _ (by positivity)

theorem le_radius (r : ℝ) {d : ℝ} (hd : 0 < d) (i : Fin 4) :
    r - 6*d ≤ radius r d i := by
  have hi : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  unfold radius
  linarith [mul_le_mul_of_nonneg_right hi hd.le]

theorem radius_gap (r : ℝ) {d : ℝ} (hd : 0 < d) {i j : Fin 4} (h : i < j) :
    radius r d j + 2*d ≤ radius r d i := by
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold radius
  linarith [mul_le_mul_of_nonneg_right hi hd.le]

def ClearOf (a : Fin 3 → ℂ) (c : ℂ) (r d : ℝ) : Prop :=
  ∀ z, ‖z-c‖ = r → ∀ k, d ≤ ‖z - a k‖

theorem clear_circle (a : Fin 3 → ℂ) (c : ℂ) (r : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ i, ClearOf a c (radius r d i) d := by
  by_contra! h
  unfold ClearOf at h
  push Not at h
  choose z hz k hk using h
  have hne {i j : Fin 4} (hij : i < j) : k i ≠ k j := by
    intro he
    have hi := hk i
    rw [he] at hi
    have hj := hk j
    rw [norm_sub_rev] at hj
    linarith [radius_gap r hd hij, hz i, hz j,
      norm_sub_le_norm_sub_add_norm_sub (z i) (a (k j)) (z j),
      norm_sub_le_norm_sub_add_norm_sub (z i) (z j) c]
  have hinj : Function.Injective k := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (hne h he).elim
    · exact h
    · exact (hne h he.symm).elim
  have := Fintype.card_le_of_injective _ hinj
  simp at this

def mark (p : Prop) (x : ℝ) : ℝ := if p then x else 0

theorem mark_nonneg (p : Prop) {x : ℝ} (h : 0 ≤ x) : 0 ≤ mark p x := by
  unfold mark; split <;> simp [h]

theorem mark_eq {p : Prop} (h : p) (x : ℝ) : mark p x = x := by simp [mark,h]

theorem mark_off {p : Prop} (h : ¬p) (x : ℝ) : mark p x = 0 := by simp [mark,h]

theorem mark_le {p : Prop} {x y : ℝ} (h : 0 ≤ y) (hy : p → x ≤ y) : mark p x ≤ y := by
  by_cases hp : p
  · rw [mark_eq hp]
    exact hy hp
  rw [mark_off hp]
  exact h

theorem Sample.Valid.cover_four {α : Type} {s : Sample α} (hs : s.Valid)
    {F : α → ℝ} {G : Fin 4 → α → ℝ} {C : ℝ}
    (hg : ∀ j i, 0 ≤ G j i) (hcover : ∀ i, ∃ j, F i ≤ G j i)
    (he : ∀ j, s.E (G j) ≤ C) : s.E F ≤ 4 * C := by
  have hp (i : α) : F i ≤ ∑ j, G j i := by
    obtain ⟨j,hj⟩ := hcover i
    exact hj.trans (Finset.single_le_sum (f := fun k => G k i)
      (fun k _ => hg k i) (Finset.mem_univ j))
  apply (hs.mono hp).trans
  rw [E_sum]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => he j))

end Milton.P4
