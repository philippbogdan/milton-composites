import Milton.P4.TraceSpectrum
import Milton.P4.Circles

/-!
The geometry of the four circles for a negative signed area.
The estimates use only the scale R and the relative area δ.
-/
noncomputable section
namespace Milton.P4

open Matrix
open scoped Matrix.Norms.Frobenius

variable {δ R : ℝ} {z : ℂ} {A : Mat}

def reach (δ R : ℝ) := 256*R/δ
def margin (δ R : ℝ) := δ*R/1024
def center (δ R : ℝ) : ℂ := ↑(reach δ R)
def yRadius (δ R : ℝ) (j : Fin 4) := radius (reach δ R - margin δ R) (margin δ R) j

theorem reach_pos (hδ : 0 < δ) (hR : 0 < R) : 0 < reach δ R := by unfold reach; positivity

theorem margin_pos (hδ : 0 < δ) (hR : 0 < R) : 0 < margin δ R := by unfold margin; positivity

theorem reach_margin (hδ : 0 < δ) (R : ℝ) : reach δ R * margin δ R = R^2/4 := by
  unfold reach margin
  field_simp
  ring

theorem reach_lower (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) : 256*R ≤ reach δ R :=
  (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (by positivity) hδ')

theorem margin_upper (hδ' : δ ≤ 1) (hR : 0 < R) : margin δ R ≤ R/1024 := by
  unfold margin
  linarith [mul_le_mul_of_nonneg_right hδ' hR.le]

theorem yRadius_pos (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (j : Fin 4) :
    0 < yRadius δ R j := by
  unfold yRadius
  linarith [reach_lower hδ hδ' hR, margin_upper hδ' hR,
    le_radius (reach δ R - margin δ R) (margin_pos hδ hR) j]

theorem y_disk (hδ : 0 < δ) (hR : 0 < R) {j}
    (hz : ‖z-center δ R‖ ≤ yRadius δ R j) :
    margin δ R ≤ z.re ∧ ‖z‖ ≤ 2*reach δ R := by
  have hu := hz.trans (radius_le _ (margin_pos hδ hR) _)
  constructor
  · have hv := Complex.re_le_norm (center δ R - z)
    rw [norm_sub_rev, Complex.sub_re, center, Complex.ofReal_re] at hv
    unfold center at hu
    linarith
  · have hv := norm_sub_norm_le z (center δ R)
    rw [center, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (reach_pos hδ hR)] at hv
    unfold center at hu
    linarith [margin_pos hδ hR]

theorem y_inside (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R)
    (hz : δ*R/64 < z.re) (hn : ‖z‖ ≤ 2*R) (j : Fin 4) :
    ‖z-center δ R‖ ≤ yRadius δ R j := by
  have h₁ : 0 ≤ reach δ R - 7 * margin δ R := by
    linarith [reach_lower hδ hδ' hR, margin_upper hδ' hR]
  have he : ‖z-center δ R‖^2 = ‖z‖^2 - 2 * reach δ R * z.re + (reach δ R)^2 := by
    simp only [center, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  apply le_trans _ (show reach δ R - 7*margin δ R ≤ yRadius δ R j by
    unfold yRadius
    linarith [le_radius (reach δ R - margin δ R) (margin_pos hδ hR) j])
  apply le_of_sq_le_sq _ h₁
  rw [he]
  have hz' : 16 * margin δ R ≤ z.re := by unfold margin; linarith
  linarith only [mul_le_mul_of_nonneg_left hz' (reach_pos hδ hR).le, reach_margin hδ R,
    pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg R, sq_nonneg (margin δ R)]

def avoids (δ R : ℝ) (j : Fin 4) (A : Mat) : Prop :=
  ∀ z : ℂ, ‖z-center δ R‖ = yRadius δ R j →
    (margin δ R)^3 ≤ ‖shiftDet (cpx A) z‖

theorem avoids_some (hδ : 0 < δ) (hR : 0 < R) (A : Mat) :
    ∃ j : Fin 4, avoids δ R j A := by
  obtain ⟨a,ha⟩ := shift_factors (cpx A)
  obtain ⟨j,hj⟩ := clear_circle a (center δ R) (reach δ R - margin δ R) (margin_pos hδ hR)
  refine ⟨j, fun z hz => ?_⟩
  rw [ha, one_mul]
  exact prod_lower (margin_pos hδ hR).le (hj z hz)

theorem avoids_residual (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) {j}
    (hz : ‖z-center δ R‖ = yRadius δ R j) (ha : avoids δ R j A)
    (hn : ‖A‖ ≤ 2*R) (w : CMat) (hw : ‖w‖ = 1) :
    δ^5 * R / 10^18 ≤ ‖act A w - (-z) • w‖ := by
  let B := z • (1:CMat) + cpx A
  have hx : ‖B‖ ≤ 2048*R/δ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_cpx]
    have hu := mul_le_mul_of_nonneg_left cunit_norm_le (norm_nonneg z)
    have hl := (y_disk hδ hR hz.le).2
    rw [show 2048*R/δ = 8 * reach δ R by unfold reach; ring]
    linarith [reach_lower hδ hδ' hR]
  have h₁ : (δ*R/1024)^3 ≤ 6 * (2048*R/δ)^2 * ‖B*w‖ := by
    apply (ha z hz).trans
    apply (det_probe B w hw).trans
    gcongr
  have he : act A w - (-z) • w = B*w := by
    rw [act, neg_smul, sub_neg_eq_add, add_comm]
    unfold B
    rw [add_mul, Matrix.smul_mul, one_mul]
  rw [he]
  field_simp at h₁ ⊢
  linarith only [h₁, norm_nonneg (B*w)]

theorem avoids_area (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) {j}
    (hz : ‖z-center δ R‖ = yRadius δ R j) (ha : avoids δ R j A)
    (hn : ‖A‖ ≤ 2*R) (w : CMat) (hw : ‖w‖ = 1) :
    ‖A‖^2 ≤ 10^37/δ^10 * ‖act A w - (-z) • w‖^2 := by
  have h₁ := avoids_residual hδ hδ' hR hz ha hn w hw
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < δ^10)]
  linarith only [pow_le_pow_left₀ (by positivity) h₁ 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      (show 0 ≤ δ^10 by positivity), sq_nonneg ‖act A w - (-z) • w‖]

end Milton.P4
