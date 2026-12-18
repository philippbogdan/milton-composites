import Milton.Common.Coating

/-!
Prescribe finitely many interface weights in advance. The same list of
integer normals works throughout the closed interval of core shares.
-/

noncomputable section
namespace Milton.Bounds
open Milton.Elastic Set

variable {d : ℕ} {P : ℝ → Set (Pair d)} {a b : Pair d}
    {I ι : Type*} [Fintype I] {f : ℝ}

def remain (c : I → ℝ) (f : ℝ) (s : Finset I) : ℝ := 1 - (1-f) * ∑ j ∈ s, c j

theorem remain_ge (hf : f ∈ Icc (0 : ℝ) 1) {c : I → ℝ}
    (hc : ∀ i, 0 < c i) (hc₁ : ∑ i, c i = 1) (s : Finset I) :
    f ≤ remain c f s := by
  have hs : ∑ j ∈ s, c j ≤ 1 := by
    rw [← hc₁]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (hc i).le)
  unfold remain
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hf.2)]

variable {c : I → ℝ} {k : I → Frequency d}

theorem coat_indices (hs : LayerSteps P b)
    (hi : ∀ r, ∀ p ∈ P r, inverses p.1 p.2) (ha : a ∈ P 1) (hb : inverses b.1 b.2)
    (hf : f ∈ Icc (0 : ℝ) 1) (hc : ∀ i, 0 < c i) (hc₁ : ∑ i, c i = 1)
    (hk : ∀ i, k i ≠ 0)
    (F Z : ι → V d) (D : I → ι → V d)
    (hF : ∀ i, a.1 (F i) = b.1 (F i) + Z i)
    (hD : ∀ j i, symbol .plus (frequency (cube d) (k j)) (D j i))
    (hZ : ∀ j i, symbol .minus (frequency (cube d) (k j)) (Z i - b.1 (D j i)))
    (s : Finset I) :
    ∃ p, Coating P a b (remain c f s) p ∧ ∀ i,
      let E := F i + (1-f) • ∑ j ∈ s, c j • D j i
      p.1 E = b.1 E + remain c f s • Z i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [remain, Finset.sum_empty, mul_zero, sub_zero, smul_zero, add_zero, one_smul]
    exact ⟨a, Coating.start ha, hF⟩
  | @insert j s hj ih =>
    obtain ⟨p,hp,he⟩ := ih
    let α := (1-f)*c j
    let E := fun i => F i + (1-f) • ∑ l ∈ s, c l • D l i
    have hα : 0 ≤ α := mul_nonneg (sub_nonneg.mpr hf.2) (hc j).le
    have hrem : remain c f (insert j s) = remain c f s - α := by
      rw [remain, Finset.sum_insert hj, remain]
      unfold α
      ring
    have hd := remain_ge hf hc hc₁ (insert j s)
    rw [hrem] at hd
    have hle : α ≤ remain c f s := sub_nonneg.mp (hf.1.trans hd)
    have hr : 0 < remain c f s := by
      rcases hf.2.eq_or_lt with h|h
      · simpa only [h, remain, sub_self, zero_mul, sub_zero] using zero_lt_one (α := ℝ)
      · exact (mul_pos (sub_pos.mpr h) (hc j)).trans_le hle
    obtain ⟨m,hm,h⟩ := coating_step hs hi hb hp hr hα hle (hk j) E Z (D j) he (hD j) (hZ j)
    rw [hrem]
    refine ⟨m,hm,fun i => ?_⟩
    have ha' : F i + (1-f) • ∑ l ∈ insert j s, c l • D l i = E i + α • D j i := by
      rw [Finset.sum_insert hj, smul_add, smul_smul]
      unfold E α
      module
    dsimp only
    rw [ha']
    exact h i

theorem coat_sum (hs : LayerSteps P b)
    (hi : ∀ r, ∀ p ∈ P r, inverses p.1 p.2) (ha : a ∈ P 1) (hb : inverses b.1 b.2)
    (hf : f ∈ Icc (0 : ℝ) 1) (hc : ∀ i, 0 < c i) (hc₁ : ∑ i, c i = 1)
    (hk : ∀ i, k i ≠ 0)
    (F Z : ι → V d) (D : I → ι → V d)
    (hF : ∀ i, a.1 (F i) = b.1 (F i) + Z i)
    (hD : ∀ j i, symbol .plus (frequency (cube d) (k j)) (D j i))
    (hZ : ∀ j i, symbol .minus (frequency (cube d) (k j)) (Z i - b.1 (D j i))) :
    ∃ p, Coating P a b f p ∧ ∀ i,
      let E := F i + (1-f) • ∑ j, c j • D j i
      p.1 E = b.1 E + f • Z i := by
  have h := coat_indices hs hi ha hb hf hc hc₁ hk F Z D hF hD hZ Finset.univ
  simpa only [remain, hc₁, mul_one, sub_sub_cancel] using h

end Milton.Bounds
