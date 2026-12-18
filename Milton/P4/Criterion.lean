import Milton.P4.Residual

/-!
# A finite-cell criterion for strict separation

All hypotheses refer to a single binary cell, with a quantitative scale
and a strict signed-area margin. The cell is common to all readings.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

def energy (D : Ix → W) : ℝ := ∑ i, ‖D i‖^2

theorem energy_nonneg (D : Ix → W) : 0 ≤ energy D :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem component_sq (D : Ix → W) (i : Ix) : ‖D i‖^2 ≤ energy D :=
  Finset.single_le_sum (f := fun j => ‖D j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable {S : Set T} [Fact (MeasurableSet S)] {K : Ratio → ℝ}
    {x b t L : ℝ} {D U J : Ix → W}

theorem score_bound (hb : 0 < b) (hf : b ≤ 1/2) (hL : 1 ≤ L)
    (hk : specimen S K) (hv : volume.real S = 1-b) (he : energy D ≤ 1)
    (ha : ∀ i, Accurate (phase S) b t L i (D i) (U i) (J i)) :
    score b t (K (high b 1 hb one_pos)) (K (high b 2 hb (by norm_num))) ≤
      energy D + 140 * L^2 * b := by
  have hb' : b < 1 := by linarith
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (ha i).loss_bound hb hb'.le hL)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hl
  apply le_of_mul_le_mul_left _ (mul_pos hb (sub_pos.mpr hb'))
  have h := score_estimate hb t hb' hk hv D J (fun i => (ha i).grad) (fun i => (ha i).div)
  have hL' : energy D ≤ L^2 := he.trans (by nlinarith)
  have hlim := mul_le_mul_of_nonneg_right hf (mul_nonneg (sq_nonneg L) (sq_nonneg b))
  unfold energy at hL' ⊢
  linarith only [h, hl, hlim, mul_le_mul_of_nonneg_right hL' (sq_nonneg b),
    mul_nonneg (sq_nonneg L) (sq_nonneg b)]

theorem weak_bound (hb : 0 < b) (hf : b ≤ 1) (hL : 1 ≤ L) (ht : |t| ≤ 1)
    (hk : specimen S K) (hv : volume.real S = 1-b)
    (hn : t + energy D - L*b ≤ energy (fun i => reference t i (D i) (U i)))
    (ha : ∀ i, Accurate (phase S) b t L i (D i) (U i) (J i)) :
    t + energy D - 52 * L^2 * b ≤ weak b hb K := by
  have hi (i : Ix) : ‖rest (phase S) (dir i)‖^2 ≤ b := by
    have h : ‖(phase S).starProjection (dir i)‖^2 = volume.real S := phase_norm_single S i
    rw [rest_sq, dir_sq, h, hv]
    linarith
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (ha i).weak_column hb ht hL (hi i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_div] at hc
  have hw : (∑ i, ‖(phase S).starProjection (first (phase S) i)‖^2) / b^2 - 3*b^2 ≤
      weak b hb K := specimen_weak hk b hb hv
  have hL' : L ≤ L^2 := by nlinarith
  unfold energy at hn ⊢
  dsimp only at hn
  linarith only [hc, hw, hn, mul_le_mul_of_nonneg_right hL' hb.le,
    mul_le_mul_of_nonneg_right (hf.trans hL) hb.le]

theorem certify (hb : 0 < b) (hf : b ≤ 1/2) (hL : 1 ≤ L)
    (ht : 1/3 < t) (ht' : t < 1/2) (hx : 0 < x)
    (hscale : 140 * L^2 * b ≤ x) (hsmall : 192 * L^2 * b ≤ Real.sqrt b)
    (hc : Cubic S) (hv : volume.real S = 1 - b)
    (he : energy D + 2*x ≤ floorValue t)
    (hn : t + energy D - L*b ≤ energy (fun i => reference t i (D i) (U i)))
    (ha : ∀ i, Accurate (phase S) b t L i (D i) (U i) (J i)) :
    ∃ β : ℝ, ∃ K, specimen S K ∧ slope K (1-b) ∧
      score b t (K (high b 1 hb one_pos)) (K (high b 2 hb (by norm_num))) ≤ β ∧
      β + x ≤ floorValue t ∧ t + β - Real.sqrt b ≤ weak b hb K := by
  obtain ⟨K,hk⟩ := hc.specimen_exists (Fact.out) (by linarith) (by linarith)
  have hs := specimen_slope hk
  rw [hv] at hs
  have he' : energy D ≤ 1 := by
    unfold floorValue at he
    nlinarith [sq_nonneg (12*t-5)]
  have ht₀ : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨_, K, hk, hs, score_bound hb hf hL hk hv he' ha, by linarith, ?_⟩
  exact le_trans (by linarith only [hsmall]) (weak_bound hb (by linarith) hL ht₀ hk hv hn ha)

end Milton.P4.Spatial
