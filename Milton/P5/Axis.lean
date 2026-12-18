import Milton.P5.Continuation
import Milton.P5.Compact

/-!
The axis limit. A positive functional measures a small band of directions
at each resolution. Its mass pays for the error in passing the diagonal
observations to the mixed one. We compare two sets of moments without
postulating any convergence rate or a common set of layer directions.
-/
noncomputable section
namespace Milton.P5
open Filter
open scoped Topology

def ex : V := fun i => if i = 0 then 1 else 0
def ey : V := fun i => if i = 1 then 1 else 0
def both : V := fun _ => 1

def cutoff (L : ℝ) : Symb := alpha (-(L^2))
def ax (L : ℝ) : Symb := evenPart ex (-(L^2))
def ay (L : ℝ) : Symb := evenPart ey (-(L^2))
def bothAx (L : ℝ) : Symb := evenPart both (-(L^2))

theorem neg_sq_lt_one (L : ℝ) : -(L^2) < 1 := by linarith only [sq_nonneg L]

theorem cutoff_apply (L : ℝ) (n : Dir) :
    cutoff L n = (1 + L^2 * Q n ^2)⁻¹ := by
  rw [cutoff, alpha_apply (neg_sq_lt_one L), neg_mul, sub_neg_eq_add]

theorem ax_apply (L : ℝ) (n : Dir) :
    ax L n = n.val 0 ^2 * cutoff L n := by
  rw [ax, evenPart, ContinuousMap.mul_apply, Hsym_apply]
  simp [ex, cutoff]

theorem ay_apply (L : ℝ) (n : Dir) :
    ay L n = n.val 1 ^2 * cutoff L n := by
  rw [ay, evenPart, ContinuousMap.mul_apply, Hsym_apply]
  simp [ey, cutoff]

theorem ax_add_ay (L : ℝ) : ax L + ay L = cutoff L := by
  ext n
  rw [ContinuousMap.add_apply, ax_apply, ay_apply, ← add_mul, unit_eq, one_mul]

theorem bothAx_eq (L : ℝ) : bothAx L = cutoff L + Q * cutoff L := by
  ext n
  rw [bothAx, evenPart, ContinuousMap.mul_apply, Hsym_apply,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, Q_apply]
  change (1*n.val 0 + 1*n.val 1)^2 * cutoff L n = _
  linarith only [congrArg (fun t => t * cutoff L n) (unit_eq n)]

theorem cutoff_mem (L : ℝ) (n : Dir) : 0 ≤ cutoff L n ∧ cutoff L n ≤ 1 := by
  rw [cutoff_apply]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

theorem admissible_axes (L : ℝ) (n : Dir) :
    0 ≤ ax L n ∧ 0 ≤ ay L n ∧ ax L n + ay L n ≤ 1 := by
  rw [← ContinuousMap.add_apply, ax_add_ay, ax_apply, ay_apply]
  exact ⟨mul_nonneg (sq_nonneg _) (cutoff_mem L n).1,
    mul_nonneg (sq_nonneg _) (cutoff_mem L n).1, (cutoff_mem L n).2⟩

private theorem cutoff_norm (L : ℝ) : ‖cutoff L‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_mem L n).1]
  exact (cutoff_mem L n).2

private theorem both_norm (L : ℝ) : ‖bothAx L‖ ≤ 2 := by
  rw [bothAx_eq]
  have hQ : ‖Q‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    simpa only [Real.norm_eq_abs] using Q_bound
  have h := (norm_mul_le Q (cutoff L)).trans
    (mul_le_mul hQ (cutoff_norm L) (norm_nonneg _) zero_le_one)
  linarith only [h, cutoff_norm L, norm_add_le (cutoff L) (Q*cutoff L)]

private theorem norm_small {L : ℝ} (hL : 0 < L) : ‖Q * cutoff L‖ ≤ L⁻¹ := by
  rw [ContinuousMap.norm_le _ (inv_nonneg.mpr hL.le)]
  intro n
  rw [ContinuousMap.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_mem L n).1,
    cutoff_apply, ← div_eq_mul_inv, ← one_div]
  have hp : 0 < 1 + L^2 * Q n ^2 := by positivity
  rw [div_le_div_iff₀ hp hL]
  nlinarith only [sq_nonneg (L*|Q n|-1), mul_nonneg hL.le (abs_nonneg (Q n)),
    congrArg (fun r => L^2 * r) (sq_abs (Q n))]

private theorem mass_drop_scalar {x : ℝ} (hx : 0 ≤ x) :
    x*((1+x)⁻¹)^2 ≤ 2*((1+x)⁻¹ - (1+4*x)⁻¹) := by
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1+4*x := by linarith
  field_simp
  nlinarith

private theorem mass_drop (L : ℝ) (n : Dir) :
    L^2 * Q n ^2 * (cutoff L n)^2 ≤ 2 * (cutoff L n - cutoff (2*L) n) := by
  rw [cutoff_apply, cutoff_apply,
    show (2*L)^2 * Q n ^2 = 4*(L^2 * Q n ^2) by ring]
  exact mass_drop_scalar (by positivity)

def loss (D : Moments) (L : ℝ) : ℝ := μ D (cutoff L) - μ D (cutoff (2*L))

private theorem diag_error {D : Moments} (h : Regular D)
    {v : V} (hv : v 0 ^2 + v 1^2 ≤ 2) (L : ℝ) :
    let A := evenPart v (-(L^2))
    0 ≤ K D A A - evenDiag D A (-(L^2)) ∧
    K D A A - evenDiag D A (-(L^2)) ≤ 8*loss D L := by
  let A := evenPart v (-(L^2))
  have he (n : Dir) : (L^2 • ((Q*A)*(Q*A))) n ≤
      ((8:ℝ) • (cutoff L - cutoff (2*L))) n := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      smul_eq_mul]
    rw [show A n = Hsym v n * cutoff L n from rfl]
    have hsq : Hsym v n ^2 ≤ 4 := by
      nlinarith only [(sq_le_sq₀ (Hsym_nonneg v n) (by norm_num : (0:ℝ) ≤ 2)).2 (Hsym_le hv n)]
    linarith only [mass_drop L n, mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ L^2 * Q n ^2 * cutoff L n ^2 by positivity)]
  have hm := h.mono _ _ he
  rw [h.smul, h.smul] at hm
  have hadd := h.add (cutoff L - cutoff (2*L)) (cutoff (2*L))
  rw [sub_add_cancel] at hadd
  dsimp only
  change 0 ≤ K D A A - evenDiag D A _ ∧ K D A A - evenDiag D A _ ≤ _
  unfold evenDiag loss
  constructor
  · linarith only [mul_nonneg (sq_nonneg L) (h.pos (Q*A))]
  · linarith only [hm,hadd,mul_le_mul_of_nonneg_left (h.dom (Q*A)) (sq_nonneg L)]

private theorem correct_both {D : Moments} (h : Regular D) {L : ℝ} (hL : 0 < L) :
    |K D (bothAx L) (bothAx L) - K D (cutoff L) (cutoff L)| ≤ 3 * L⁻¹ := by
  have ha : |K D (Q*cutoff L) (bothAx L)| ≤ L⁻¹ * 2 :=
    (h.pair_bound _ _).trans (mul_le_mul (norm_small hL) (both_norm L)
       (norm_nonneg _) (inv_nonneg.mpr hL.le))
  have hb : |K D (cutoff L) (Q*cutoff L)| ≤ 1 * L⁻¹ :=
    (h.pair_bound _ _).trans (mul_le_mul (cutoff_norm L) (norm_small hL)
       (norm_nonneg _) zero_le_one)
  have he : K D (bothAx L) (bothAx L) - K D (cutoff L) (cutoff L) =
      K D (Q*cutoff L) (bothAx L) + K D (cutoff L) (Q*cutoff L) := by
    rw [bothAx_eq, h.pair_add, h.pair_add_right]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [ha,hb])

section Transfer
variable {D E : Moments} {law : Law}
    (hD : Regular D) (hE : Regular E) (d : Fits D law) (e : Fits E law)
include hD hE d e

private theorem diagonal_le {v z : V} (hv : v 0^2 + v 1^2 ≤ 2)
    (hz : v 0*z 0 + v 1*z 1 = 1) (L : ℝ) :
    let A := evenPart v (-(L^2))
    K D A A ≤ K E A A + 8 * loss D L := by
  have he := (continue_tests hD hE d e hv hz (neg_sq_lt_one L)).2
  linarith only [he,(diag_error hD hv L).2,(diag_error hE hv L).1]

theorem mass_axes (L : ℝ) :
    μ D (ax L) = μ E (ax L) ∧ μ D (ay L) = μ E (ay L) := by
  constructor
  · exact (continue_tests hD hE d e (v := ex) (z := ex) (by norm_num [ex])
      (by norm_num [ex]) (neg_sq_lt_one L)).1
  · exact (continue_tests hD hE d e (v := ey) (z := ey) (by norm_num [ey])
      (by norm_num [ey]) (neg_sq_lt_one L)).1

private theorem mass_cutoff (L : ℝ) : μ D (cutoff L) = μ E (cutoff L) := by
  obtain ⟨hx,hy⟩ := mass_axes hD hE d e L
  rw [← ax_add_ay, hD.add, hE.add, hx, hy]

theorem mixed_le {L : ℝ} (hL : 0 < L) :
    K D (ax L) (ay L) ≤ K E (ax L) (ay L) + 12 * loss E L + 3 * L⁻¹ := by
  have hx : K E (ax L) (ax L) ≤ K D (ax L) (ax L) + 8*loss E L :=
    diagonal_le hE hD e d (v := ex) (z := ex) (by norm_num [ex]) (by norm_num [ex]) L
  have hy : K E (ay L) (ay L) ≤ K D (ay L) (ay L) + 8*loss E L :=
    diagonal_le hE hD e d (v := ey) (z := ey) (by norm_num [ey]) (by norm_num [ey]) L
  have hb : K D (bothAx L) (bothAx L) ≤ K E (bothAx L) (bothAx L) + 8*loss D L :=
    diagonal_le hD hE d e (v := both) (z := fun _ => 1/2)
      (by norm_num [both]) (by norm_num [both]) L
  have he : loss D L = loss E L := by
    rw [loss, loss, mass_cutoff hD hE d e L, mass_cutoff hD hE d e (2*L)]
  have hsum : K D (cutoff L) (cutoff L) ≤ K E (cutoff L) (cutoff L) +
      8*loss E L + 6*L⁻¹ := by
    linarith only [hb,he, (abs_le.mp (correct_both hD hL)).1,
      (abs_le.mp (correct_both hE hL)).2]
  simp only [← ax_add_ay, hD.pair_add, hD.pair_add_right, hD.symm (ay L) (ax L),
    hE.pair_add, hE.pair_add_right, hE.symm (ay L) (ax L)] at hsum
  linarith only [hsum,hx,hy]

theorem residual_le {L : ℝ} (hL : 0 < L) :
    residual D (ax L) (ay L) ≤
      residual E (ax L) (ay L) + 90000*loss E L + 22500*L⁻¹ := by
  have hf := (d.identify e (v := ex) (e := ex) (by norm_num [ex]) (by norm_num [ex])
    (s := 1/4) (by norm_num) (by norm_num)).1
  obtain ⟨hx,hy⟩ := mass_axes hD hE d e L
  rw [residual,residual,hf,hx,hy]
  linarith only [mixed_le hD hE d e hL]

/-- A pointwise limit, even of convex mixtures, must obey the limiting
test on any cell where the two selected modes converge. -/
theorem test_limit (ho : Obstruct D) {m r : ℝ}
    (hm : Tendsto (fun L => μ E (cutoff L)) atTop (𝓝 m))
    (hr : Tendsto (fun L => residual E (ax L) (ay L)) atTop (𝓝 r)) :
    1/225 ≤ r := by
  have h₂ : Tendsto (fun L : ℝ => 2*L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hδ : Tendsto (loss E) atTop (𝓝 (m-m)) := hm.sub (hm.comp h₂)
  have hsmall := (hr.add (hδ.const_mul 90000)).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 22500)
  rw [sub_self, mul_zero, mul_zero, add_zero, add_zero] at hsmall
  apply ge_of_tendsto hsmall
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (ho _ _ (admissible_axes L)).trans (residual_le hD hE d e hL)

end Transfer
end Milton.P5
