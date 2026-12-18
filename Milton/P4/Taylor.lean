import Milton.P4.Score
import Milton.P6.Cell
import Milton.P6.FourierTrace
import Milton.P6.Windows

/-!
Weak-contrast readings of the same binary cell. For the derivative we
need the first-order error bound. A second substitution into the projected
equation and the Fourier trace identity give the third-order test.
-/
noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory Filter
open scoped Topology InnerProductSpace Classical

private theorem re_inner (x y : W) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have h := norm_sub_sq (𝕜 := ℂ) x y
  rw [RCLike.re_eq_complex_re] at h
  linarith only [h, norm_sub_sq_real x y]

private theorem real_mul (x y : W) (t : ℝ) :
    ⟪x, (t : ℂ) • y⟫_ℝ = t * ⟪x, y⟫_ℝ := by
  rw [re_inner, re_inner, inner_smul_right, Complex.re_ofReal_mul]

private theorem proj_symm (P : Submodule ℂ W) [P.HasOrthogonalProjection] (x y : W) :
    ⟪P.starProjection x, y⟫_ℝ = ⟪x, P.starProjection y⟫_ℝ := by
  rw [re_inner, re_inner, P.inner_starProjection_left_eq_right]

private theorem proj_sq (P : Submodule ℂ W) [P.HasOrthogonalProjection] (x : W) :
    ⟪x, P.starProjection x⟫_ℝ = ‖P.starProjection x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, proj_symm,
    Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]

private theorem proj_le (P : Submodule ℂ W) [P.HasOrthogonalProjection]
    (x y : W) (hx : ‖x‖ ≤ 1) :
    |⟪P.starProjection x, y⟫_ℝ| ≤ ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) ((P.norm_starProjection_apply_le _).trans hx))

/-- If r is the gradient correction at positive contrast increment t,
then testing the correction equation against r controls its size. -/
private theorem correction_norm (M : Submodule ℂ W) [M.HasOrthogonalProjection]
    {p r : W} (hp : ‖p‖ ≤ 1) (hr : r ∈ G) {t : ℝ} (ht : 0 < t)
    (he : r = (-t) • (p + G.starProjection (M.starProjection r))) :
    ‖r‖ ≤ t := by
  have hr' := Submodule.starProjection_eq_self_iff.mpr hr
  have h := congrArg (fun v => ⟪r, v⟫_ℝ) he
  change ⟪r, r⟫_ℝ = ⟪r, (-t) • (p + G.starProjection (M.starProjection r))⟫_ℝ at h
  rw [real_inner_self_eq_norm_sq, real_inner_smul_right, inner_add_right,
    ← proj_symm G, hr', proj_sq] at h
  have h1 := (abs_real_inner_le_norm r p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  have h2 : ‖r‖^2 ≤ t * ‖r‖ := by
    linarith only [h, mul_le_mul_of_nonneg_left (neg_le_of_abs_le h1) ht.le,
      mul_nonneg ht.le (sq_nonneg ‖M.starProjection r‖)]
  by_contra! h3
  nlinarith only [h2, mul_pos (ht.trans h3) (sub_pos.mpr h3)]

/-- A single direction. The same fourth-order error works at every
fraction, with no restriction on the geometry. -/
private theorem third_order (M : Submodule ℂ W) [M.HasOrthogonalProjection]
    {p r : W} (hp : ‖p‖ ≤ 1) (hg : p ∈ G) {t : ℝ} (ht : 0 < t)
    (he : r = (-t) • (p + G.starProjection (M.starProjection r))) (hr : ‖r‖ ≤ t) :
    -(t^2) * ‖p‖^2 + t^3 * ‖M.starProjection p‖^2 - t^4 ≤ t * ⟪p, r⟫_ℝ := by
  have h₁ := congrArg (fun v => ⟪p, v⟫_ℝ) he
  rw [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    ← proj_symm G, Submodule.starProjection_eq_self_iff.mpr hg, ← proj_symm M] at h₁
  have h₂ := congrArg (fun v => ⟪M.starProjection p, v⟫_ℝ) he
  rw [real_inner_smul_right, inner_add_right, proj_symm M p p, proj_sq M] at h₂
  have h₃ := (proj_le M p (G.starProjection (M.starProjection r)) hp).trans
    ((G.norm_starProjection_apply_le _).trans ((M.norm_starProjection_apply_le _).trans hr))
  rw [h₁, h₂]
  linarith only [mul_le_mul_of_nonneg_left (neg_le_of_abs_le h₃) (pow_pos ht 3).le]

theorem load_single (i : Fin 3) :
    load (Pi.single i 1) = axis i (mode 0) := by
  apply PiLp.ext
  intro j
  rw [axis_apply, mode_zero]
  change Lp.const 2 (volume : Measure T) ((Pi.single i 1 : Fin 3 → ℂ) j) = _
  by_cases h : j = i <;> simp [h]

theorem phase_single (S : Set T) [hs : Fact (MeasurableSet S)] (i : Fin 3) :
    (phase S).starProjection (load (Pi.single i 1)) = axis i (mask S) := by
  apply PiLp.ext
  intro j
  apply Lp.ext
  filter_upwards [phase_apply S (load (Pi.single i 1)) j,
    Lp.coeFn_const 2 (volume : Measure T) ((Pi.single i 1 : Fin 3 → ℂ) j),
    Lp.coeFn_zero ℂ 2 (volume : Measure T), indicator2_ae hs.out] with x hx hc hz hS
  rw [hx, axis_apply]
  change (if x ∈ S then Lp.const 2 (volume : Measure T) ((Pi.single i 1 : Fin 3 → ℂ) j) x else 0) = _
  rw [hc]
  by_cases h : j = i <;> simp [h, mask, hS]

private theorem single_norm (i : Fin 3) :
    ‖load (Pi.single i 1)‖ = 1 := by
  rw [load_single, LinearIsometry.norm_map, mode_norm]

theorem phase_norm_single (S : Set T) [hs : Fact (MeasurableSet S)] (i : Fin 3) :
    ‖(phase S).starProjection (load (Pi.single i 1))‖^2 = volume.real S := by
  rw [phase_single, LinearIsometry.norm_map, mask, norm_indicator2 hs.out,
    Real.sq_sqrt measureReal_nonneg]

theorem second_order_trace (S : Set T) [hs : Fact (MeasurableSet S)] :
    ∑ i : Fin 3, ‖G.starProjection ((phase S).starProjection
      (load (Pi.single i 1)))‖^2 = volume.real S * (1-volume.real S) := by
  simp only [phase_single]
  rw [fourier_trace, mask_inner hs.out, Complex.norm_of_nonneg measureReal_nonneg,
    mask, norm_indicator2 hs.out, Real.sq_sqrt measureReal_nonneg]
  ring


private theorem equations {S : Set T} [Fact (MeasurableSet S)] {e : Fin 3 → ℂ} {E J : W}
    {z : ℂ} (h : Solves S z e E J) (t : ℝ) (hz : z - 1 = (t : ℂ)) :
    let r := E - load e
    let p := G.starProjection ((phase S).starProjection (load e))
    r = (-t) • (p + G.starProjection ((phase S).starProjection r)) ∧
    ⟪load e, J⟫_ℝ = ‖load e‖^2 + t * ‖(phase S).starProjection (load e)‖^2 +
      t * ⟪p, r⟫_ℝ := by
  let r := E - load e
  have hr : r ∈ G := h.1
  have hr' := Submodule.starProjection_eq_self_iff.mpr hr
  have hJ : J = load e + r + (t : ℂ) • ((phase S).starProjection (load e) +
      (phase S).starProjection r) := by
    rw [fieldLaw_eq h.2.2, fieldLaw, hz, ← map_add, show load e + r = E by unfold r; abel]
  constructor
  · have he := G.starProjection_apply_eq_zero_iff.mpr h.2.1
    rw [hJ, map_add, map_add, map_smul, map_add, hr',
      G.starProjection_apply_eq_zero_iff.mpr (load_mem e), zero_add, Complex.coe_smul] at he
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left he
  · have ho : ⟪load e, r⟫_ℝ = 0 := by
      rw [re_inner, (G.mem_orthogonal' _).mp (load_mem e) r hr, Complex.zero_re]
    have hc : ⟪load e, (phase S).starProjection r⟫_ℝ =
        ⟪G.starProjection ((phase S).starProjection (load e)), r⟫_ℝ := by
      rw [proj_symm G, hr', proj_symm]
    rw [hJ, inner_add_right, inner_add_right, real_mul,
      inner_add_right, real_inner_self_eq_norm_sq, ho, add_zero, proj_sq, hc]
    change _ = _ + t * ⟪G.starProjection ((phase S).starProjection (load e)), r⟫_ℝ
    ring

/-- The linear derivative and a lower bound through the cubic term. -/
theorem specimen_increment {S : Set T} {K : Ratio → ℝ}
    (h : specimen S K) [Fact (MeasurableSet S)]
    (z : Ratio) (t : ℝ) (ht : 0 < t) (hz : z.val = 1 + t) (i : Fin 3) :
    let p := G.starProjection ((phase S).starProjection (load (Pi.single i 1)))
    |(K z - 1) / t - volume.real S| ≤ t ∧
    t^3 * ‖(phase S).starProjection p‖^2 - t^4 ≤
      K z - 1 - volume.real S * t + t^2 * ‖p‖^2 := by
  obtain ⟨E, J, hs, hj⟩ := h.2.2.2 z (Pi.single i 1)
  have hz' : (z.val : ℂ) - 1 = (t : ℂ) := by rw [hz]; push_cast; ring
  obtain ⟨he, hrel⟩ := equations hs t hz'
  have hid : ⟪load (Pi.single i 1), J⟫_ℝ = K z := by
    rw [re_inner, load_single, ← mean_inner, hj i, Pi.single_eq_same,
      mul_one, Complex.ofReal_re]
  rw [hid, single_norm, one_pow, phase_norm_single] at hrel
  let p := G.starProjection ((phase S).starProjection (load (Pi.single i 1)))
  let r := E - load (Pi.single i 1)
  have hp : ‖p‖ ≤ 1 := (G.norm_starProjection_apply_le _).trans
    (((phase S).norm_starProjection_apply_le _).trans_eq (single_norm i))
  have hr : ‖r‖ ≤ t := correction_norm (phase S) hp hs.1 ht he
  constructor
  · have hi : (K z - 1) / t - volume.real S = ⟪p, r⟫_ℝ := by
      rw [sub_eq_iff_eq_add, div_eq_iff ht.ne']
      unfold p r
      linarith only [hrel]
    rw [hi]
    exact (abs_real_inner_le_norm p r).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hr)
  · have hi := third_order (phase S) hp (G.starProjection_apply_mem _) ht he hr
    linarith only [hrel, hi]

theorem specimen_slope {S : Set T} {K : Ratio → ℝ}
    (h : specimen S K) : slope K (volume.real S) := by
  let : Fact (MeasurableSet S) := ⟨h.1⟩
  let one : Ratio := ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  have ht : Tendsto (fun z : Ratio => z.val) (𝓝[>] one) (𝓝 (1:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_subtype_val.tendsto one)
  have hd : Tendsto (fun z : Ratio => z.val - 1) (𝓝[>] one) (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const 1
  unfold slope
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (1:ℝ) < z.val at hz
  rw [Real.norm_eq_abs]
  exact (specimen_increment h z (z.val-1) (sub_pos.mpr hz) (by ring) 0).1

theorem specimen_weak {S : Set T} {K : Ratio → ℝ}
    (h : specimen S K) [Fact (MeasurableSet S)] (b : ℝ) (hb : 0 < b)
    (hv : volume.real S = 1 - b) :
    (∑ i : Fin 3, ‖(phase S).starProjection
      (G.starProjection ((phase S).starProjection (load (Pi.single i 1))))‖ ^ 2)
      / b ^ 2 - 3 * b ^ 2 ≤ weak b hb K := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (specimen_increment h (low b hb) (b^4) (pow_pos hb 4) rfl i).2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    second_order_trace, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  rw [weak, le_div_iff₀ (by positivity), sub_mul, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hb.ne')]
  linarith only [hs]

end Milton.P4
