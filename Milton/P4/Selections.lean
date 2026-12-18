import Milton.P4.SpectralBasic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Local selections in an eigenframe

Each terminal sample keeps or discards each eigenvalue. Negative
eigenvalues must always be kept. A common entry at a split supplies a
left kernel vector. Degenerate splits are removed, so a branch of zero
probability cannot impose an extra restriction on negative eigenvalues.
-/

noncomputable section
namespace Milton.P4.Patch

open Matrix
open scoped Matrix.Norms.Frobenius

variable {d : Fin 3 → Vec} {g p : Vec}

/-- Expected selected eigenvalues and expected area. -/
private def Reach (d : Fin 3 → Vec) (g p : Vec) (a : ℝ) : Prop :=
  (∀ i, g i < 0 → p i = 1) →
    ∃ l : Sample Mat, Mixture (spectral d g) l ∧
      l.E id = spectral d (fun i => p i * g i) ∧ l.E area = a

private theorem bit (hd : Frame d) (hp : ∀ i, p i = 0 ∨ p i = 1)
    {a : ℝ} (ha : a = p 0 * g 0 * (p 1 * g 1 + p 2 * g 2) + p 1 * g 1 * (p 2 * g 2)) :
    Reach d g p a := by
  intro hn
  let v := fun i => p i * g i
  have hk : ∀ i, 0 ≤ (g - v) i := by
    intro i
    change 0 ≤ g i - p i * g i
    by_cases h : g i < 0
    · simp [hn i h]
    rcases hp i with he | he <;> simp [he, le_of_not_gt h]
  have hz : (g - v) * v = 0 := by
    funext i
    rcases hp i with he | he <;> simp [v, he]
  refine ⟨.atom (spectral d v),
    .atom _ (spectral_isSymm _ _) ?_ ?_, rfl, ?_⟩
  · rw [← spectral_sub]
    exact spectral_posSemidef d hk
  · rw [← spectral_sub, spectral_mul hd, hz, spectral_zero]
  · rw [Sample.E, spectral_area hd]
    exact ha.symm

private theorem one_of_average {θ x y : ℝ} (hp : 0 < θ) (hq : θ < 1)
    (hx : x ≤ 1) (hy : y ≤ 1) (he : θ * x + (1-θ) * y = 1) :
    x = 1 ∧ y = 1 := by
  have hv := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq.le)
  have he' : x = 1 := by
    by_contra hn
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx hn) hp]
  rw [he'] at he
  exact ⟨he', mul_left_cancel₀ (sub_pos.mpr hq).ne' (show (1-θ)*y = (1-θ)*1 by linarith)⟩

private theorem blend (hd : Frame d) {θ a b c : ℝ} {q r : Vec}
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ≤ 1) (hr : ∀ i, r i ≤ 1)
    (i : Fin 3) (hi : q i = r i)
    (hl : Reach d g q b) (hv : Reach d g r c)
    (hp : ∀ j, p j = θ * q j + (1-θ) * r j)
    (ha : a = θ * b + (1-θ) * c) : Reach d g p a := by
  rcases eq_or_lt_of_le hθ.1 with h0 | h0
  · have h : p = r := by funext j; simpa [← h0] using hp j
    have h' : a = c := by simpa [← h0] using ha
    rw [h, h']
    exact hv
  rcases eq_or_lt_of_le hθ.2 with h1 | h1
  · have h : p = q := by funext j; simpa [h1] using hp j
    have h' : a = b := by simpa [h1] using ha
    rw [h, h']
    exact hl
  intro hn
  have hn' (j) (hj : g j < 0) := one_of_average h0 h1 (hq j) (hr j)
    ((hp j).symm.trans (hn j hj))
  obtain ⟨l, h₁, e₁, a₁⟩ := hl (fun j hj => (hn' j hj).1)
  obtain ⟨s, h₂, e₂, a₂⟩ := hv (fun j hj => (hn' j hj).2)
  refine ⟨.mix θ l s, .mix θ l s hθ h₁ h₂ ⟨d i, hd.ne_zero i, ?_⟩, ?_, ?_⟩
  · rw [e₁, e₂, vecMul_sub, spectral_vecMul hd, spectral_vecMul hd, hi, sub_self]
  · rw [Sample.E, e₁, e₂, ← spectral_smul, ← spectral_smul, ← spectral_add]
    congr 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp j, add_mul, mul_assoc]
  · rw [Sample.E_mix, a₁, a₂, ha]

private theorem shares {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, t * (x + y) = x ∧ (1-t) * (x + y) = y := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · refine ⟨0, by simp, ?_, ?_⟩ <;> linarith
  have he := div_mul_cancel₀ x h.ne'
  exact ⟨x/(x+y), ⟨div_nonneg hx h.le, (div_le_one h).mpr (by linarith)⟩,
    he, by rw [sub_mul, one_mul, he]; ring⟩

/-- One transverse bit, the other fixed to zero. -/
private def leg (b : Bool) (x y : ℝ) : Vec :=
  if b then ![x,y,0] else ![x,0,y]

private theorem leg_le (b : Bool) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    ∀ i, leg b x y i ≤ 1 := by
  intro i
  cases b <;> fin_cases i <;> simp [leg, hx, hy]

private theorem leg_bit (hd : Frame d) (b : Bool) {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    Reach d g (leg b x y) (x * g 0 * (y * g (if b then 1 else 2))) := by
  apply bit hd
  · intro i
    cases b <;> fin_cases i <;> simp [leg, hx, hy]
  · cases b <;> simp [leg]

private theorem leg_single (hd : Frame d) (b : Bool) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    Reach d g (leg b x y) 0 := by
  obtain ⟨t, ht, h₁, h₂⟩ := shares hx hy
  have hu : Reach d g (leg b t (1-t)) 0 := by
    refine blend hd ht (leg_le b le_rfl zero_le_one) (leg_le b zero_le_one le_rfl)
      (if b then 2 else 1) ?_ (leg_bit hd b (.inr rfl) (.inl rfl))
      (leg_bit hd b (.inl rfl) (.inr rfl)) ?_ ?_
    · cases b <;> rfl
    · intro i
      cases b <;> fin_cases i <;> simp [leg]
    · ring
  refine blend hd ⟨add_nonneg hx hy, hs⟩ (leg_le b ht.2 (sub_le_self _ ht.1))
    (leg_le b zero_le_one zero_le_one) (if b then 2 else 1) ?_ hu
    (leg_bit hd b (.inl rfl) (.inl rfl)) ?_ ?_
  · cases b <;> rfl
  · intro i
    cases b <;> fin_cases i <;> simp [leg, mul_comm (x+y), h₁, h₂]
  · ring

private theorem leg_independent (hd : Frame d) (b : Bool) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Reach d g (leg b x y) (x * g 0 * (y * g (if b then 1 else 2))) := by
  have hb {z : ℝ} (hz : z = 0 ∨ z = 1) :
      Reach d g (leg b z y) (z * g 0 * (y * g (if b then 1 else 2))) := by
    have h : z ≤ 1 := hz.elim (fun e => e ▸ zero_le_one) (fun e => e.le)
    refine blend hd hy (leg_le b h le_rfl) (leg_le b h zero_le_one) 0 ?_
      (leg_bit hd b hz (.inr rfl)) (leg_bit hd b hz (.inl rfl)) ?_ ?_
    · cases b <;> rfl
    · intro i
      cases b <;> fin_cases i <;> simp [leg] <;> ring
    · ring
  refine blend hd hx (leg_le b le_rfl hy.2) (leg_le b zero_le_one hy.2)
    (if b then 2 else 1) ?_ (hb (.inr rfl)) (hb (.inl rfl)) ?_ ?_
  · cases b <;> rfl
  · intro i
    cases b <;> fin_cases i <;> simp [leg] <;> ring
  · ring

private theorem join_legs (hd : Frame d) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hs : p 1 + p 2 ≤ 1) (c : ℝ)
    (hb : ∀ b : Bool, Reach d g (leg b (p 0) (p 1 + p 2))
      (c * ((p 1 + p 2) * g (if b then 1 else 2)))) :
    Reach d g p (c * (p 1 * g 1 + p 2 * g 2)) := by
  obtain ⟨t, ht, h₁, h₂⟩ := shares (hp 1).1 (hp 2).1
  refine blend hd ht (leg_le true (hp 0).2 hs) (leg_le false (hp 0).2 hs)
    0 rfl (hb true) (hb false) ?_ ?_
  · intro i
    fin_cases i <;> simp [leg, h₁, h₂]
    ring
  · change c * (p 1 * g 1 + p 2 * g 2) =
      t * (c * ((p 1 + p 2) * g 1)) + (1-t) * (c * ((p 1 + p 2) * g 2))
    calc
      _ = c * (t * (p 1 + p 2) * g 1 + (1-t) * (p 1 + p 2) * g 2) := by rw [h₁,h₂]
      _ = _ := by ring

/-- At most one eigendirection is selected on each leaf. -/
theorem singles (hd : Frame d) (hg : ∀ i, 0 ≤ g i)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∑ i, p i ≤ 1) :
    ∃ l : Sample Mat, Mixture (spectral d g) l ∧
      l.E id = spectral d (fun i => p i * g i) ∧ l.E area = 0 := by
  rw [Fin.sum_univ_three] at hs
  have hh := add_nonneg (hp 1).1 (hp 2).1
  have hs' : p 1 + p 2 ≤ 1 := by linarith [(hp 0).1]
  have h : Reach d g p (0 * (p 1 * g 1 + p 2 * g 2)) := by
    refine join_legs hd hp hs' 0 ?_
    intro b
    rw [zero_mul]
    exact leg_single hd b (hp 0).1 hh (by linarith)
  rw [zero_mul] at h
  exact h (fun i hi => ((hg i).not_gt hi).elim)

/-- The first bit is independent of the two disjoint transverse bits. -/
theorem independent (hd : Frame d) (hg : ∀ i, g i < 0 → p i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : p 1 + p 2 ≤ 1) :
    ∃ l : Sample Mat, Mixture (spectral d g) l ∧
      l.E id = spectral d (fun i => p i * g i) ∧
      l.E area = p 0 * g 0 * (p 1 * g 1 + p 2 * g 2) :=
  join_legs hd hp hs (p 0 * g 0) (fun b => leg_independent hd b (hp 0)
    ⟨add_nonneg (hp 1).1 (hp 2).1, hs⟩) hg

end Milton.P4.Patch
