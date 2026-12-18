import Milton.Defs.P7
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Doubly coated disk coefficients

The intermediate conductivity is a positive combination of the inner
shell coefficient and a weighted harmonic mean. Both the positive-real
and the strictly passive cases have nonzero coating denominators.
-/

noncomputable section
namespace Milton.P7

/-- Four scalar identities for the constant, exterior, shell and core
contributions to the two periodic fields. -/
structure Matching (p q z σ τ k : ℂ) : Prop where
  outside : z + q * σ * (8/17) = q
  body : z - q * σ * (9/34) = k * (1 + σ * (9/34))
  shell : k + p * τ * (15/32) = p
  cavity : k - p * τ * (17/64) = q * (1 + τ * (17/64))

private theorem lin_ne {p q : ℂ} (h : admissible p q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℂ) * p + (b : ℂ) * q ≠ 0 := by
  intro he
  rcases h with ⟨hp, _, hq, _⟩ | ⟨hp, hq⟩
  · have hr := congrArg Complex.re he
    simp at hr
    exact (add_pos (mul_pos ha hp) (mul_pos hb hq)).ne' hr
  · have hi := congrArg Complex.im he
    simp at hi
    exact (add_pos (mul_pos ha hp) (mul_pos hb hq)).ne' hi

private theorem inner_den (p q : ℂ) :
    coatDen q p (15/32) = (47 * p + 17 * q) / 32 := by
  unfold coatDen
  push_cast
  ring

private theorem outer_den (k q : ℂ) :
    coatDen k q (8/17) = (9 * k + 25 * q) / 17 := by
  unfold coatDen
  push_cast
  ring

private theorem inner_formula {p q : ℂ} (hd : 47 * p + 17 * q ≠ 0) :
    coat q p (15/32) = (17*p + 1920 * (p*q/(47*p+17*q))) / 47 := by
  unfold coat
  rw [inner_den]
  push_cast
  have hd' : p * 47 + q * 17 ≠ 0 := by
    rw [mul_comm p, mul_comm q]
    exact hd
  field_simp [hd, hd']
  ring

private theorem inner_admissible {p q : ℂ} (h : admissible p q)
    (hd : 47 * p + 17 * q ≠ 0) : admissible (coat q p (15/32)) q := by
  have hden := Complex.normSq_pos.mpr hd
  rw [inner_formula hd]
  rcases h with ⟨hp, hp', hq, hq'⟩ | ⟨hp, hq⟩
  · left
    refine ⟨?_, ?_, hq, hq'⟩
    · have hh : 0 < (p*q/(47*p+17*q)).re := by
        rw [Complex.div_re]
        norm_num [hp', hq']
        positivity
      norm_num
      positivity
    · have hh : (p*q/(47*p+17*q)).im = 0 := by
        rw [Complex.div_im]
        norm_num [hp', hq']
      norm_num [hp', hh]
  · right
    have hp₀ : 0 < Complex.normSq p :=
      Complex.normSq_pos.mpr fun e => by simp [e] at hp
    have hq₀ : 0 < Complex.normSq q :=
      Complex.normSq_pos.mpr fun e => by simp [e] at hq
    have hh : 0 < (p*q/(47*p+17*q)).im := by
      rw [Complex.div_im, ← sub_div]
      apply div_pos _ hden
      have he : (p*q).im * (47*p+17*q).re - (p*q).re * (47*p+17*q).im =
          47 * Complex.normSq p * q.im + 17 * Complex.normSq q * p.im := by
        norm_num [Complex.normSq_apply]
        ring
      rw [he]
      positivity
    refine ⟨?_, hq⟩
    norm_num
    positivity

theorem coat_safe {p q : ℂ} (h : admissible p q) :
    coatDen q p (15/32) ≠ 0 ∧ coatDen (coat q p (15/32)) q (8/17) ≠ 0 := by
  have h₁ : 47 * p + 17 * q ≠ 0 := by
    simpa using lin_ne h (a := 47) (b := 17) (by norm_num) (by norm_num)
  have h₂ : 9 * coat q p (15/32) + 25 * q ≠ 0 := by
    simpa using lin_ne (inner_admissible h h₁) (a := 9) (b := 25) (by norm_num) (by norm_num)
  rw [inner_den, outer_den]
  exact ⟨div_ne_zero h₁ (by norm_num), div_ne_zero h₂ (by norm_num)⟩

private theorem body_match (k q : ℂ) (hd : coatDen k q (8/17) ≠ 0) :
    let σ := -2 * (k-q) / coatDen k q (8/17)
    let z := coat k q (8/17)
    z + q * σ * (8/17) = q ∧
    z - q * σ * (9/34) = k * (1 + σ * (9/34)) := by
  dsimp only [coat]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    unfold coatDen
    push_cast
    ring

private theorem shell_match (p q : ℂ) (hd : coatDen q p (15/32) ≠ 0) :
    let τ := 2 * (p-q) / coatDen q p (15/32)
    let k := coat q p (15/32)
    k + p * τ * (15/32) = p ∧
    k - p * τ * (17/64) = q * (1 + τ * (17/64)) := by
  dsimp only [coat]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    unfold coatDen
    push_cast
    ring

theorem disk_matching {p q : ℂ} (h : admissible p q) :
    ∃ σ τ k, Matching p q (disk p q) σ τ k := by
  obtain ⟨h₁, h₂⟩ := coat_safe h
  have ho := body_match _ _ h₂
  have hi := shell_match _ _ h₁
  exact ⟨_, _, _, ho.1, ho.2, hi.1, hi.2⟩

theorem benchmark_admissible : admissible metal host := by
  right
  norm_num [metal, host]

theorem benchmark_disk : disk metal host = 4 * Complex.I := by
  have hk : coat host metal (15/32) = (-1701 + 475 * Complex.I) / 373 := by
    apply Complex.ext <;>
      norm_num [metal, host, coat, coatDen, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  rw [disk, hk]
  apply Complex.ext <;>
    norm_num [host, coat, coatDen, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end Milton.P7
