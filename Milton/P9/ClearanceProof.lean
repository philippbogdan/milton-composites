import Milton.P9.Clearance
import Milton.P9.Casings

/-!
A crossing column can meet only the two neighboring copies of the bulk.
The tangential tile fits in one open period. The inset of the core
exceeds the half-height of the column, so the core misses all copies.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set

namespace Collar

theorem near_face {m x r : ℝ} (hm : 0 < m) (hx : |x-m| < r) (n : ℤ) :
    x + m*n ∉ Icc r (m-r) := by
  intro h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  rcases le_or_gt 0 n with hn|hn
  · have he := mul_nonneg hm.le (show (0:ℝ) ≤ n by exact_mod_cast hn)
    linarith [h.2]
  · have he : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [h.1,mul_le_mul_of_nonneg_left he hm.le]

theorem first_two {m x : ℝ} {n : ℤ} (hm : 0 < m) (hx : x ∈ Ioo 0 m)
    (hy : x + m*n ∈ Ioo 0 (2*m)) : n = 0 ∨ n = 1 := by
  by_contra h
  rcases le_or_gt 0 n with hn|hn
  · have he : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith [hx.1,hy.2,mul_le_mul_of_nonneg_left he hm.le]
  · have he : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [hx.2,hy.1,mul_le_mul_of_nonneg_left he hm.le]

theorem first_only {m x : ℝ} {n : ℤ} (hm : 0 < m) (hx : x ∈ Ioo 0 m)
    (hy : x + m*n ∈ Ioo 0 m) : n = 0 := by
  rcases first_two hm hx (n := n) ⟨hy.1,by linarith [hy.2]⟩ with hn|hn
  · exact hn
  · rw [hn,Int.cast_one,mul_one] at hy
    linarith [hx.1,hy.2]

theorem unit_scale {d : ℕ} {L : Lattice d} {m : ℝ} (hm : 0 < m)
    (hL : ∀ x, L x = m • x) {x : X d} (hx : ∀ i, x i ∈ Ioo 0 m) :
    x ∈ openPeriod L := by
  refine ⟨fun i => x i/m,Set.mem_pi.mpr (fun i _ => ?_),?_⟩
  · exact ⟨div_pos (hx i).1 hm,(div_lt_one hm).mpr (hx i).2⟩
  · rw [hL]
    funext i
    exact mul_div_cancel₀ _ hm.ne'

end Collar

open Collar

theorem clearance {d M : ℕ} {γ : Type} [Fintype γ]
    {t s : Fin d → Fin d} {u : γ → ℝ} {w ρ : ℝ} {U : Set (X d)}
    (h : Chamber t s u w ρ M U)
    (ht : ∀ i, t i ≠ i) (hw : 0 < w) (hw' : w < 1/64) (hM : 4 ≤ M)
    (hρ : 0 < ρ) {L : Lattice d} (hL : ∀ x, L x = (M:ℝ) • x) :
    Clearance L t u w ρ M := by
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hm : (0:ℝ) < M := by linarith
  have shift {x : X d} (hx : ∀ i, x i ∈ Ioo (8*w) ((M:ℝ)+8*w)) :
      x ∈ shifted L (baseShift d w) := by
    apply unit_scale hm hL
    intro i
    change x i - 8*w ∈ Ioo 0 ((M:ℝ))
    constructor <;> linarith [(hx i).1,(hx i).2]
  have center (j : Lane d M γ) : anchor t u j j.1 = M := by
    rw [anchor,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (ht _).symm,smul_zero,add_zero]
    simp [tileCenter]
  have axial (j : Lane d M γ) {x : X d} (hx : x ∈ casing j.1 (anchor t u j) w ρ) :
      |x j.1 - M| ≤ 6*w := by
    simpa only [center] using hx.1
  have tangent (j : Lane d M γ) {x : X d} (hx : x ∈ casing j.1 (anchor t u j) w ρ)
      (k) (hk : k ≠ j.1) : 1/4 ≤ x k ∧ x k ≤ (M:ℝ)-1/4 := by
    have hd : x ∈ casing j.1 (anchor t u j) w (2*ρ) :=
      ⟨hx.1,fun l hl => (hx.2 l hl).trans (by linarith)⟩
    apply tile_bounds (index_lt j k hk)
    simpa only [tileCenter,dite_eq_right hk,index] using h.fit j x hd k hk
  have inside {x : X d} (hx : x ∈ bulk d M w) (i) : x i ∈ Ioo 0 (M:ℝ) := by
    constructor <;> linarith [(hx i).1,(hx i).2]
  have clear {x : X d} {i : Fin d} (hx : |x i - M| < 3/4*w) :
      x ∉ orbit L (bulk d M w) := by
    rintro ⟨n,hn⟩
    rw [hL] at hn
    exact near_face hm hx (n i) (by
      constructor <;> linarith [show 3*w/4 ≤ x i + M*(n i:ℝ) from (hn i).1,
        show x i + M*(n i:ℝ) ≤ (M:ℝ)-3*w/4 from (hn i).2])
  refine ⟨?_,fun _ hx => unit_scale hm hL (inside hx),?_,fun _ hx => shift hx.1,?_,
    center,?_,?_,?_,fun _ _ _ hx => clear hx⟩
  · have he : bulk d M w =
        Icc (fun _ : Fin d => 3*w/4) (fun _ => (M:ℝ)-3*w/4) := by
      ext x
      exact ⟨fun hx => ⟨fun i => (hx i).1,fun i => (hx i).2⟩,fun hx i => ⟨hx.1 i,hx.2 i⟩⟩
    rw [he]
    exact isCompact_Icc
  · intro x hx i
    constructor <;> linarith [(hx i).1,(hx i).2]
  · apply disjoint_left.mpr
    intro x hx
    obtain ⟨i,hi⟩ := hx.2
    exact clear (i := i) (by linarith)
  · intro j x hx
    apply shift
    intro k
    by_cases hk : k = j.1
    · rw [hk]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (axial j hx)
      constructor <;> linarith
    · obtain ⟨h₁,h₂⟩ := tangent j hx k hk
      constructor <;> linarith
  · intro j
    apply disjoint_left.mpr
    rintro x hx ⟨n,hn⟩
    rw [hL] at hn
    exact near_face hm ((axial j hx).trans_lt (show 6*w < 8*w by linarith)) (n j.1)
      ⟨(hn j.1).1.le,(hn j.1).2.le⟩
  · intro j x hx n y z hz
    have hy (i) : y i = M*(n i:ℝ) := by
      unfold y
      rw [hL]
      rfl
    have hzero (k) (hk : k ≠ j.1) : y k = 0 := by
      obtain ⟨h₁,h₂⟩ := tangent j hz k hk
      have he : x k + M*(n k:ℝ) ∈ Ioo 0 (M:ℝ) := by
        rw [← hy]
        change z k ∈ Ioo 0 (M:ℝ)
        constructor <;> linarith
      rw [hy,first_only hm (inside hx k) he,Int.cast_zero,mul_zero]
    have he : x j.1 + M*(n j.1:ℝ) ∈ Ioo 0 (2*(M:ℝ)) := by
      rw [← hy]
      change z j.1 ∈ Ioo 0 (2*(M:ℝ))
      obtain ⟨h₁,h₂⟩ := abs_le.mp (axial j hz)
      constructor <;> linarith
    rcases first_two hm (n := n j.1) (inside hx j.1) he with hn|hn
    · have h0 : y = 0 := by
        funext k
        by_cases hk : k = j.1
        · rw [hk,hy,hn,Int.cast_zero,mul_zero]
          rfl
        · exact hzero k hk
      left
      refine ⟨h0,?_⟩
      rw [show z = x from by rw [show z = x+y from rfl,h0,add_zero]]
      linarith [(hx j.1).2]
    · right
      constructor
      · funext k
        rw [step,Pi.smul_apply]
        by_cases hk : k = j.1
        · rw [hk,hy,hn,Int.cast_one,Pi.single_eq_same,smul_eq_mul]
        · rw [hzero k hk,Pi.single_eq_of_ne hk,smul_zero]
      · rw [show z j.1 = x j.1 + y j.1 from rfl,hy,hn,Int.cast_one,mul_one]
        linarith [(hx j.1).1]

end Milton.P9
