import Milton.P4.Spectrum
import Milton.P4.Coordinates

/-!
A convex lift which changes nothing through order two on the nonpositive
side. Its Hessian is the scaled original Hessian plus a positive rank-one
term. The gluing at zero uses matching one-sided derivatives twice.
-/
noncomputable section
namespace Milton.P4.Patch
open Matrix Set Filter Topology Potential
open scoped Matrix.Norms.Frobenius

private theorem positive_pow (n : ℕ) (hn : 1 < n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ n) ((n : ℝ) * max t 0 ^ (n-1)) t := by
  have h0 : n ≠ 0 := by omega
  have h1 : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [max_eq_right ht.le, zero_pow h1, mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with y hy
    simp [max_eq_right (le_of_lt hy), h0]
  · rw [max_self, zero_pow h1, mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
      intro y hy
      simp [max_eq_right (show y ≤ 0 from hy), h0]
    · have hp : HasDerivAt (fun x : ℝ => x ^ n) 0 0 := by
        simpa only [zero_pow h1, mul_zero] using hasDerivAt_pow n (0:ℝ)
      apply hp.hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro y hy
      rw [max_eq_left (show 0 ≤ y from hy)]
  · rw [max_eq_left ht.le]
    apply (hasDerivAt_pow n t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with y hy
    rw [max_eq_left (le_of_lt hy)]

private theorem d_cube (t : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ 3) (3 * max t 0 ^ 2) t := by
  simpa using positive_pow 3 (by decide) t

private theorem d_square (t : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * max x 0 ^ 2) (6 * max t 0) t := by
  convert (positive_pow 2 (by decide) t).const_mul (3:ℝ) using 1
  norm_num
  ring

private theorem smooth_cube : ContDiff ℝ 2 (fun x : ℝ => max x 0 ^ 3) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t => (d_cube t).differentiableAt,
    by simp, ?_⟩
  rw [show deriv (fun x : ℝ => max x 0 ^ 3) = (fun t => 3 * max t 0 ^ 2) from
    funext fun t => (d_cube t).deriv]
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (d_square t).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => 3 * max x 0 ^ 2) = (fun t => 6 * max t 0) from
    funext fun t => (d_square t).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

def lift (q : Vec → ℝ) (x : Vec) : ℝ := max (q x) 0 ^ 3

variable {q : Vec → ℝ}

theorem lift_smooth (h : ContDiff ℝ 2 q) : ContDiff ℝ 2 (lift q) :=
  smooth_cube.comp h

theorem lift_deriv (h : ContDiff ℝ 2 q) (x : Vec) :
    fderiv ℝ (lift q) x = (3 * max (q x) 0 ^ 2) • fderiv ℝ q x :=
  ((d_cube (q x)).comp_hasFDerivAt x (h.differentiable (by norm_num) x).hasFDerivAt).fderiv

theorem lift_hess (h : ContDiff ℝ 2 q) (x : Vec) :
    hess (lift q) x = (3 * max (q x) 0 ^ 2) • hess q x + (6 * max (q x) 0) •
      Matrix.vecMulVec (fun i => fderiv ℝ q x (Pi.single i 1))
        (fun i => fderiv ℝ q x (Pi.single i 1)) := by
  have hd : HasFDerivAt (fun y => 3 * max (q y) 0 ^ 2) ((6 * max (q x) 0) • fderiv ℝ q x) x :=
    (d_square (q x)).comp_hasFDerivAt x (h.differentiable (by norm_num) x).hasFDerivAt
  have hc : ContDiff ℝ 1 (fderiv ℝ q) := h.fderiv_right (by norm_num)
  ext i j
  have hp : ContDiff ℝ 1 (fun y => fderiv ℝ q y (Pi.single j 1)) := hc.clm_apply contDiff_const
  simp only [hess, Matrix.of_apply, lift_deriv h, smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply]
  rw [fderiv_fun_mul hd.differentiableAt (hp.differentiable one_ne_zero x), hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem lift_lower (h : ContDiff ℝ 2 q) {x : Vec} {c : ℝ} (hc : Lower (hess q x) c) :
    Lower (hess (lift q) x) (3*c*(max (q x) 0)^2) := by
  intro v
  rw [lift_hess h, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, show 3*c*(max (q x) 0)^2 = 3*(max (q x) 0)^2*c by ring, mul_assoc]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hc v) (by positivity)) ?_
  rw [← vecMul_transpose, transpose_smul, transpose_vecMulVec, vecMul_smul, vecMul_vecMulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (mul_self_nonneg _)

end Milton.P4.Patch
