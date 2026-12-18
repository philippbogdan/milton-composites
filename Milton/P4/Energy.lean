import Milton.P4.Trials
import Mathlib.Tactic.LinearCombination

/-!
# A score upper bound from a single periodic gradient trial

For each unit loading e choose a mean-zero gradient D, and put
Y=t e − Π(χ e)/b + D. The first energy is tested with e+Y and
the second with e+2Y. The exact cancellations use the Fourier
trace identity. A solenoidal trial J close to χY supplies the
reverse estimate at the second reading.
-/

noncomputable section
namespace Milton.P4.Spatial

open Milton.P6 MeasureTheory
open scoped Milton.P6 InnerProductSpace Classical

abbrev dir (i : Ix) : W := load (basis i)

theorem dir_sq (i : Ix) : ‖dir i‖^2 = 1 := by
  rw [dir, load_basis, LinearIsometry.norm_map, mode_norm, one_pow]

variable (M : Submodule ℂ W) [M.HasOrthogonalProjection]

def first (i : Ix) : W := G.starProjection (M.starProjection (dir i))

def candidate (b t : ℝ) (i : Ix) (D : W) : W :=
  t • dir i - b⁻¹ • first M i + D

def discrepancy (b t : ℝ) (i : Ix) (D J : W) : W :=
  b • D + (2 : ℝ) • (M.starProjection (candidate M b t i D) - J)

def loss (b : ℝ) (R : W) : ℝ :=
  ‖R‖^2 + ‖R - M.starProjection R‖^2 / (b/2)

theorem first_grad (i : Ix) : first M i ∈ G :=
  G.starProjection_apply_mem _

theorem admissible (b t c : ℝ) (i : Ix) (D : W) (hd : D ∈ G) :
    dir i + c • candidate M b t i D - (1 + c * t) • dir i ∈ G := by
  convert smul_grad (G.sub_mem hd (smul_grad (first_grad M i) b⁻¹)) c using 1
  unfold candidate
  module

/-- The trial current has no singular factor as b tends to zero. -/
def dual (b t : ℝ) (i : Ix) (J : W) : W :=
  M.starProjection (dir i) - first M i + (b/2 + b*t) • dir i + (2:ℝ) • J

theorem dual_div (b t : ℝ) (i : Ix) (J : W) (hj : J ∈ Gᗮ) :
    dual M b t i J ∈ Gᗮ :=
  Gᗮ.add_mem (Gᗮ.add_mem (Submodule.sub_starProjection_mem_orthogonal _)
    (smul_div (load_mem _) _)) (smul_div hj _)

theorem flux_difference {b : ℝ} (hb : 0 < b) (t : ℝ) (i : Ix) (D J : W) :
    flux M (b/2) (dir i + (2:ℝ) • candidate M b t i D) - dual M b t i J =
      discrepancy M b t i D J := by
  rw [flux, smul_add, map_add, proj_smul, smul_smul,
    show b/2 * 2 = b by ring, dual, discrepancy]
  have hy : b • candidate M b t i D = (b*t) • dir i - first M i + b • D := by
    rw [candidate, smul_add, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [hy]
  module

theorem power_expansion (c d : ℝ) (i : Ix) (Y : W) :
    power M d (dir i + c • Y) =
      d * (1 + 2*c*⟪dir i,Y⟫_ℝ + c^2*‖Y‖^2) + ‖M.starProjection (dir i)‖^2 +
      2*c*⟪M.starProjection (dir i),Y⟫_ℝ + c^2*‖M.starProjection Y‖^2 := by
  have he : ⟪M.starProjection (dir i),M.starProjection Y⟫_ℝ =
      ⟪M.starProjection (dir i),Y⟫_ℝ := by
    rw [proj_pair, proj_twice, proj_pair]
  rw [power, map_add, proj_smul, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
    real_inner_smul_right, sq_smul, sq_smul, he, dir_sq]
  ring

theorem first_pair (i : Ix) (D : W) (hd : D ∈ G) :
    ⟪M.starProjection (dir i), D⟫_ℝ = ⟪first M i, D⟫_ℝ := by
  rw [first, proj_pair G, Submodule.starProjection_eq_self_iff.mpr hd]

theorem candidate_identity {b : ℝ} (hb : 0 < b) (t : ℝ) (i : Ix) (D : W) (hd : D ∈ G) :
    let Y := candidate M b t i D
    2 * power M b (dir i + (1:ℝ) • Y) - (1/2) * power M (b/2) (dir i + (2:ℝ) • Y) =
      (3/2+2*t)*‖M.starProjection (dir i)‖^2 + b*(7/4+3*t+t^2) +
      b*‖D‖^2 - ‖first M i‖^2/b := by
  let Y := candidate M b t i D
  have h₁ : ⟪dir i, first M i⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (normal (first_grad M i) (load_mem _))
  have h₂ : ⟪dir i, D⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (normal hd (load_mem _))
  have h₃ : ⟪dir i, Y⟫_ℝ = t := by
    unfold Y candidate
    rw [inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, h₁, h₂, real_inner_self_eq_norm_sq, dir_sq]
    ring
  have h₄ : ⟪M.starProjection (dir i),Y⟫_ℝ = t * ‖M.starProjection (dir i)‖^2 -
      b⁻¹ * ‖first M i‖^2 + ⟪first M i, D⟫_ℝ := by
    unfold Y candidate
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      first_pair M i D hd, first_pair M i _ (first_grad M i),
      real_inner_self_eq_norm_sq, real_inner_comm (dir i), proj_sq]
  have h₅ : ‖Y‖^2 = t^2 + (b⁻¹)^2 * ‖first M i‖^2 -
      2*b⁻¹*⟪first M i, D⟫_ℝ + ‖D‖^2 := by
    unfold Y candidate
    rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, h₁, h₂,
      sq_smul, sq_smul, dir_sq]
    ring
  change 2 * power M b (dir i + (1:ℝ) • Y) - (1/2) * power M (b/2) (dir i + (2:ℝ) • Y) = _
  rw [power_expansion, power_expansion, h₃, h₄, h₅]
  field_simp
  ring

variable {S : Set T} [Fact (MeasurableSet S)] {K : Ratio → ℝ}
    {b : ℝ} (hb : 0 < b) (t : ℝ)

theorem high_scale {c : ℝ} (hc : 0 < c) :
    (b/c) * ((high b c hb hc).val - 1) = 1 := by
  simp only [high, add_sub_cancel_left]
  field_simp

/-- One column. The negative coefficient uses a current trial in addition
to the gradient trial. -/
theorem one_column (hk : specimen S K) (i : Ix) (D J : W) (hd : D ∈ G) (hj : J ∈ Gᗮ) :
    2 * ((1 + t)^2 * (b * K (high b 1 hb one_pos))) -
      (1/2) * ((1 + 2*t)^2 * (b/2 * K (high b 2 hb (by norm_num)))) ≤
    (3/2+2*t)*volume.real S + b*(7/4+3*t+t^2) +
      b*‖D‖^2 - ‖first (phase S) i‖^2/b +
      loss (phase S) b (discrepancy (phase S) b t i D J) / 2 := by
  let Y := candidate (phase S) b t i D
  have h₁ := (trial hk hb (high b 1 hb one_pos)
    (by simpa only [div_one] using high_scale hb one_pos) _ i _
    (admissible (phase S) b t 1 i D hd) 0 Gᗮ.zero_mem).1
  have h₂ := (trial hk (half_pos hb) (high b 2 hb (by norm_num))
    (high_scale hb (by norm_num)) _ i _
    (admissible (phase S) b t 2 i D hd) _ (dual_div (phase S) b t i J hj)).2
  have h₃ := candidate_identity (phase S) hb t i D hd
  have hm : ‖(phase S).starProjection (dir i)‖^2 = volume.real S :=
    phase_norm_single S i
  dsimp only at h₃
  rw [hm] at h₃
  rw [one_mul] at h₁
  rw [flux_difference _ hb] at h₂
  unfold loss
  linarith only [h₁, h₂, h₃]

theorem scale_score {b : ℝ} (hb : 0 < b) (hf : b < 1) (t k₁ k₂ : ℝ) :
    b*(1-b)*score b t k₁ k₂ =
      3 * (2 * ((1 + t)^2 * (b*k₁)) - (1/2) * ((1+2*t)^2 * (b/2*k₂))) -
      3 * ((3/2+2*t)*(1-b) + b*(7/4+3*t+t^2)) + (1-b) := by
  have hp := sub_pos.mpr hf
  unfold score
  field_simp
  ring

/-- Bound on the actual readings on the same periodic cell. -/
theorem score_estimate (hf : b < 1) (hk : specimen S K) (hv : volume.real S = 1 - b)
    (D J : Ix → W) (hd : ∀ i, D i ∈ G) (hj : ∀ i, J i ∈ Gᗮ) :
    b*(1-b)*score b t (K (high b 1 hb one_pos)) (K (high b 2 hb (by norm_num))) ≤
      b*(∑ i, ‖D i‖^2) +
      (∑ i, loss (phase S) b (discrepancy (phase S) b t i (D i) (J i))) / 2 := by
  have hw : ∑ i, ‖first (phase S) i‖^2 = volume.real S * (1-volume.real S) :=
    second_order_trace S
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => one_column hb t hk i (D i) (J i) (hd i) (hj i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_div, ← Finset.mul_sum, Finset.card_univ, Ix, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, hw, hv] at ha
  rw [scale_score hb hf]
  linarith only [ha, show (1-b)*(1-(1-b))/b = 1-b by field_simp; ring]

end Milton.P4.Spatial
