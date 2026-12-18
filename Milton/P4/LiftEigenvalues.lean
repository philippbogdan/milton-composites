import Milton.P4.Weyl

/-!
Pointwise lifting near the central matrix. The transverse eigenvalues
control the determinant error both before and after the positive lift.
-/
noncomputable section
namespace Milton.P4.Patch

open Matrix
open scoped Matrix.Norms.Frobenius

def center : Mat := Matrix.diagonal ![0,33/20,33/20]

namespace LiftEstimate

private def axes : Fin 3 → Vec := fun i j => if i=j then 1 else 0
private def base : Vec := ![0,33/20,33/20]

private theorem axes_frame : Frame axes := by
  intro i j
  simp [axes, dotProduct]

private theorem base_mono : Monotone base := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [base] at *

private theorem center_spectral : center = spectral axes base := by
  have he : Matrix.of axes = (1:Mat) := by ext i j; simp [axes, Matrix.one_apply]
  rw [spectral_repr, he, transpose_one, one_mul, mul_one]
  rfl

variable {A N : Mat} {d e : Fin 3 → Vec} {g h : Vec} {α κ η q : ℝ}

theorem close (hd : Frame d) (he : Frame e) (hg : Monotone g) (hh : Monotone h)
    (i : Fin 3) :
    g i - ‖spectral e h - spectral d g‖ ≤ h i ∧
    h i ≤ g i + ‖spectral e h - spectral d g‖ := by
  have hl := weyl hd he hg hh _ (lower_neg_norm _) i
  have hu := weyl he hd hh hg _ (lower_neg_norm _) i
  rw [norm_sub_rev] at hu
  constructor <;> linarith only [hl,hu]

private theorem transverse (ha : α ∈ Set.Icc (2/5:ℝ) (1/2))
    {x y : ℝ} (hx : x ∈ Set.Icc (-(1/8:ℝ)) (1/8)) (hy : y ∈ Set.Icc (3/2:ℝ) 2) :
    α - (x-1)*(y-1) ∈ Set.Icc (1/2:ℝ) 2 := by
  have h₁ := mul_nonneg (show 0 ≤ 1-x-7/8 by linarith [hx.2])
    (show 0 ≤ y-1-1/2 by linarith [hy.1])
  have h₂ := mul_nonneg (show 0 ≤ 9/8-(1-x) by linarith [hx.1])
    (show 0 ≤ y-1 by linarith [hy.1])
  constructor
  · linarith only [ha.1,hx.2,hy.1,h₁]
  · linarith only [ha.2,hy.2,h₂]

theorem controls (hd : Frame d) (hg : Monotone g)
    (ha : α ∈ Set.Icc (2/5:ℝ) (1/2)) (hc : ‖spectral d g - center‖ ≤ 1/8) :
    (∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2) ∧
    (∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2) := by
  rw [center_spectral] at hc
  have h0 := close axes_frame hd base_mono hg 0
  have h1 := close axes_frame hd base_mono hg 1
  have h2 := close axes_frame hd base_mono hg 2
  have hg0 : g 0 ∈ Set.Icc (-(1/8:ℝ)) (1/8) := by
    change 0 - _ ≤ g 0 ∧ g 0 ≤ 0 + _ at h0
    constructor <;> linarith only [hc,h0.1,h0.2]
  have hg1 : g 1 ∈ Set.Icc (3/2:ℝ) 2 := by
    change 33/20 - _ ≤ g 1 ∧ g 1 ≤ 33/20 + _ at h1
    constructor <;> linarith only [hc,h1.1,h1.2]
  have hg2 : g 2 ∈ Set.Icc (3/2:ℝ) 2 := by
    change 33/20 - _ ≤ g 2 ∧ g 2 ≤ 33/20 + _ at h2
    constructor <;> linarith only [hc,h2.1,h2.2]
  constructor
  · intro i hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact hg1
    · exact hg2
  · intro i hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact transverse ha hg0 hg2
    · exact transverse ha hg0 hg1

theorem det_error (hd : Frame d) (hk : κ ∈ Set.Icc (0:ℝ) (1/8))
    (hg : ∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2)
    (hs : ∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2)
    (hdet : |(spectral d g - κ • stress α (spectral d g)).det| ≤ η) :
    |g 0 - κ * stresses α g 0| ≤ η := by
  have hp (i : Fin 3) (hi : i ≠ 0) : 1 ≤ g i - κ * stresses α g i := by
    have h := mul_le_mul_of_nonneg_left (hs i hi).2 hk.1
    linarith only [h,hk.2,(hg i hi).1]
  rw [stress_spectral hd, ← spectral_smul, ← spectral_sub, det_spectral hd] at hdet
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_mul] at hdet
  have h1 := (hp 1 (by decide)).trans (le_abs_self _)
  have h2 := (hp 2 (by decide)).trans (le_abs_self _)
  exact ((le_mul_of_one_le_right (abs_nonneg _) h1).trans
    (le_mul_of_one_le_right (by positivity) h2)).trans hdet

theorem det_bounds (hd : Frame d)
    (hs : ∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2)
    (hq : q = (stress α (spectral d g)).det) :
    (q ≤ 0 → 4*q ≤ stresses α g 0 ∧ stresses α g 0 ≤ q/4) ∧
    (0 < q → q/4 ≤ stresses α g 0 ∧ stresses α g 0 ≤ 4*q) := by
  have hs1 := hs 1 (by decide)
  have hs2 := hs 2 (by decide)
  let a := stresses α g 1 * stresses α g 2
  have ha : 1/4 ≤ a := by
    exact (show (1/4:ℝ) = 1/2 * (1/2) by norm_num).le.trans
      (mul_le_mul hs1.1 hs2.1 (by norm_num) (by linarith [hs1.1]))
  have hb : a ≤ 4 := by
    exact (mul_le_mul hs1.2 hs2.2 (by linarith [hs2.1]) (by norm_num)).trans
      (show (2:ℝ)*2 ≤ 4 by norm_num)
  have h0 : 0 < a := by linarith only [ha]
  rw [stress_spectral hd, det_spectral hd, mul_assoc] at hq
  change q = stresses α g 0 * a at hq
  constructor
  · intro h
    have hn := nonpos_of_mul_nonpos_left (hq ▸ h : stresses α g 0 * a ≤ 0) h0
    constructor <;> linarith only [hq, mul_le_mul_of_nonpos_left ha hn,
      mul_le_mul_of_nonpos_left hb hn]
  · intro h
    have hp := pos_of_mul_pos_left (hq ▸ h : 0 < stresses α g 0 * a) h0.le
    constructor <;> linarith only [hq, mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hb hp.le]

theorem stress_drop (α : ℝ)
    (hg : ∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2)
    (hh : ∀ i, i ≠ 0 → h i ∈ Set.Icc (3/2:ℝ) 2)
    (hm : ∀ i, g i ≤ h i) (hu : ∀ i, h i ≤ g i + η) :
    stresses α g 0 - 2*η ≤ stresses α h 0 ∧ stresses α h 0 ≤ stresses α g 0 := by
  change α - (g 1-1)*(g 2-1) - 2*η ≤ α - (h 1-1)*(h 2-1) ∧
    α - (h 1-1)*(h 2-1) ≤ α - (g 1-1)*(g 2-1)
  have h1 := hg 1 (by decide)
  have h2 := hg 2 (by decide)
  have h3 := hh 1 (by decide)
  have h4 := hh 2 (by decide)
  constructor
  · have hA := mul_le_of_le_one_right (sub_nonneg.mpr (hm 1))
      (show h 2-1 ≤ 1 by linarith [h4.2])
    have hB := mul_le_of_le_one_left (sub_nonneg.mpr (hm 2))
      (show g 1-1 ≤ 1 by linarith [h1.2])
    linarith only [hA,hB,hu 1,hu 2]
  · exact sub_le_sub_left (mul_le_mul (sub_le_sub_right (hm 1) 1) (sub_le_sub_right (hm 2) 1)
      (by linarith [h2.1]) (by linarith [h3.1])) _

end LiftEstimate

open LiftEstimate

theorem lift_eigenvalues {A N : Mat} {α κ c η : ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm)
    (ha : α ∈ Set.Icc (2/5:ℝ) (1/2)) (hk : κ ∈ Set.Icc (0:ℝ) (1/8))
    (hc : 0 ≤ c) (_he : 0 ≤ η)
    (hclose : ‖A - center‖ ≤ 1/20)
    (hdet : |(A - κ • stress α A).det| ≤ η)
    (hq : |(stress α A).det| ≤ 1)
    (hlo : Lower N (c * (max (stress α A).det 0)^2))
    (hhi : ‖N‖ ≤ max (stress α A).det 0 / 128) :
    let q := (stress α A).det
    ∃ d : Fin 3 → Vec, Frame d ∧ ∃ g : Vec, Monotone g ∧ A+N = spectral d g ∧
      (∀ i, i ≠ 0 → g i ∈ Set.Icc (3/2:ℝ) 2) ∧
      (∀ i, i ≠ 0 → stresses α g i ∈ Set.Icc (1/2:ℝ) 2) ∧
      (q ≤ 0 → 4*q ≤ stresses α g 0 ∧ stresses α g 0 ≤ q/4 ∧
        |g 0 - κ * stresses α g 0| ≤ η) ∧
      (0 < q → q/8 ≤ stresses α g 0 ∧ stresses α g 0 ≤ 4*q ∧
        κ * stresses α g 0 + c*q^2 - η ≤ g 0 ∧
        Lower (A+N) (c*q^2 - η) ∧ Lower (stress α (A+N)) (q/8)) := by
  let q := (stress α A).det
  change |q| ≤ 1 at hq
  change Lower N (c * (max q 0)^2) at hlo
  change ‖N‖ ≤ max q 0 / 128 at hhi
  have hq1 := (le_abs_self q).trans hq
  have hn : ‖A+N-center‖ ≤ 1/8 := by
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    have hx : max q 0 ≤ 1 := max_le hq1 zero_le_one
    linarith only [hx,hhi,hclose]
  obtain ⟨d,hd,g,hg,hgA⟩ := ordered hA
  obtain ⟨e,he',h,hh,hhN⟩ := ordered (hA.add hN)
  have hab : spectral e h - spectral d g = N := by
    rw [← hhN, ← hgA, add_sub_cancel_left]
  have hg' := controls hd hg ha (show ‖spectral d g-center‖ ≤ 1/8 from
    hgA ▸ (show ‖A-center‖ ≤ 1/8 by linarith only [hclose]))
  have hh' := controls he' hh ha (hhN ▸ hn)
  have herr := det_error hd hk hg'.1 hg'.2 (hgA ▸ hdet)
  have hq' : q = (stress α (spectral d g)).det := by unfold q; rw [hgA]
  obtain ⟨hneg,hpos⟩ := det_bounds hd hg'.2 hq'
  have hlow (i : Fin 3) : g i + c*(max q 0)^2 ≤ h i :=
    weyl hd he' hg hh _ (hab.symm ▸ hlo) i
  have hmon (i : Fin 3) : g i ≤ h i :=
    (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))).trans (hlow i)
  have hu (i : Fin 3) : h i ≤ g i + ‖N‖ := by
    rw [← hab]
    exact (close hd he' hg hh i).2
  refine ⟨e,he',h,hh,hhN,hh'.1,hh'.2,?_,?_⟩
  · intro hn
    change q ≤ 0 at hn
    have hz : ‖N‖ ≤ 0 := by simpa only [max_eq_right hn, zero_div] using hhi
    have heq : h = g := by
      funext i
      exact le_antisymm (by linarith only [hu i,hz]) (hmon i)
    rw [heq]
    exact ⟨(hneg hn).1,(hneg hn).2,herr⟩
  · intro hp
    change 0 < q at hp
    obtain ⟨hs,hs'⟩ := stress_drop α hg'.1 hh'.1 hmon hu
    rw [max_eq_left hp.le] at hhi
    have hl : q/8 ≤ stresses α h 0 := by linarith only [hs,hhi,(hpos hp).1,hp]
    have hg0 : κ * stresses α h 0 + c*q^2 - η ≤ h 0 := by
      have hw := hlow 0
      rw [max_eq_left hp.le] at hw
      exact by linarith only [hw, (abs_le.mp herr).1, mul_le_mul_of_nonneg_left hs' hk.1]
    refine ⟨hl,hs'.trans (hpos hp).2,hg0,?_,?_⟩
    · rw [hhN, lower_spectral he']
      intro i
      have h0 := hh (show (0:Fin 3) ≤ i by omega)
      have hss : 0 ≤ stresses α h 0 := (by positivity : 0 ≤ q/8).trans hl
      linarith only [hg0,h0,mul_nonneg hk.1 hss]
    · rw [hhN, stress_spectral he', lower_spectral he']
      intro i
      by_cases hi : i = 0
      · subst i
        exact hl
      exact (show q/8 ≤ 1/2 by linarith only [hq1]).trans (hh'.2 _ hi).1

end Milton.P4.Patch
