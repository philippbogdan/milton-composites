import Milton.P4.PatchBounds

/-!
# Uniform signs for the nearly quadratic determinant
-/

noncomputable section
namespace Milton.P4.Patch.Profile
open Matrix Potential
open scoped Matrix.Norms.Frobenius

def smallWeight := min 1 (min Q₀ (min Q₁ Q₂))
def largeWeight := 1+Q₀+Q₁+2*Q₂
def slope := smallWeight/(16*largeWeight)

theorem weight_bounds :
    0 < smallWeight ∧ smallWeight ≤ 1 ∧
      smallWeight ≤ Q₀ ∧ smallWeight ≤ Q₁ ∧ smallWeight ≤ Q₂ := by
  obtain ⟨h₀,h₁,h₂⟩ := positive_weights
  unfold smallWeight
  exact ⟨by positivity, min_le_left _ _, min_le_of_right_le (min_le_left _ _),
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
    min_le_of_right_le (min_le_of_right_le (min_le_right _ _))⟩

theorem large_one : 1 ≤ largeWeight := by
  unfold largeWeight
  linarith only [positive_weights]

theorem slope_bounds : 0 < slope ∧ slope ≤ smallWeight/16 ∧ slope ≤ 1 := by
  obtain ⟨hw,hw',_⟩ := weight_bounds
  have hL := large_one
  have hL' : 0 < largeWeight := by linarith
  have he : slope ≤ smallWeight/16 :=
    div_le_div_of_nonneg_left hw.le (by norm_num) (by linarith)
  exact ⟨div_pos hw (by positivity), he, by linarith⟩

private theorem quadratic_derivative (δ : ℝ) (z : Vec) (i : Fin 3) :
    fderiv ℝ (quadratic δ) z (Pi.single i 1) = 2 * ![Q₁,Q₂,Q₂] i * z i := by
  have hp (j : Fin 3) : HasFDerivAt (fun y : Vec => y j)
      (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ) z :=
    (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).hasFDerivAt
  have hd (u : ℝ) := hasFDerivAt_const (𝕜 := ℝ) u z
  have h := ((hd (-Q₀*δ^2)).fun_add ((hd Q₁).fun_mul ((hp 0).pow 2))).fun_add
    ((hd Q₂).fun_mul (((hp 1).pow 2).fun_add ((hp 2).pow 2)))
  unfold quadratic
  rw [h.fderiv]
  fin_cases i <;> norm_num [Pi.single_apply,nsmul_eq_mul] <;> ring

private theorem quadratic_hessian (δ : ℝ) (z : Vec) :
    hess (quadratic δ) z = Matrix.diagonal ![2*Q₁,2*Q₂,2*Q₂] := by
  ext i j
  simp only [hess, Matrix.of_apply, quadratic_derivative]
  have hp : HasFDerivAt (fun y : Vec => y j)
      (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ) z :=
    (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).hasFDerivAt
  have h := (hasFDerivAt_const (𝕜 := ℝ) (2 * ![Q₁,Q₂,Q₂] j) z).fun_mul hp
  rw [h.fderiv]
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]

theorem quadratic_lower (δ : ℝ) (z : Vec) :
    Lower (hess (quadratic δ) z) (2*smallWeight) := by
  rw [quadratic_hessian]
  intro v
  obtain ⟨_,_,_,h₁,h₂⟩ := weight_bounds
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (v 2))]

theorem quadratic_bounds (δ : ℝ) (z : Vec) :
    smallWeight*‖z‖^2 - largeWeight*δ^2 ≤ quadratic δ z ∧
    quadratic δ z ≤ largeWeight*‖z‖^2 - smallWeight*δ^2 := by
  obtain ⟨hw,_,h₀,h₁,h₂⟩ := weight_bounds
  obtain ⟨h₃,h₄,h₅⟩ := positive_weights
  have hx (i : Fin 3) : (z i)^2 ≤ ‖z‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
  have hn : ‖z‖^2 ≤ (z 0)^2+(z 1)^2+(z 2)^2 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖)
      Finset.univ_nonempty
    have h : ‖z‖ ≤ ‖z i‖ := (pi_norm_le_iff_of_nonempty z).mpr
      fun j => hi j (Finset.mem_univ j)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [Real.norm_eq_abs, sq_abs]
    fin_cases i <;> norm_num <;> linarith only [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  unfold quadratic
  constructor
  · have ht : Q₀ ≤ largeWeight := by unfold largeWeight; linarith
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg δ),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (z 0)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (z 1)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (z 2)),mul_le_mul_of_nonneg_left hn hw.le]
  · have ht : Q₁+2*Q₂ ≤ largeWeight := by unfold largeWeight; linarith
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right h₀ (sq_nonneg δ),mul_le_mul_of_nonneg_left (hx 0) h₄.le,
      mul_le_mul_of_nonneg_left (hx 1) h₅.le,mul_le_mul_of_nonneg_left (hx 2) h₅.le]

private theorem small_cone {x y : ℝ} (_hy : 0 ≤ y) (hx : 0 ≤ x) (hxy : x ≤ slope*y) :
    2*largeWeight*x^2 ≤ smallWeight/8*y^2 := by
  have hL : 0 < largeWeight := by linarith [large_one]
  have hs : x^2 ≤ slope*y^2 := by
    refine (pow_le_pow_left₀ hx hxy 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_of_le_one slope_bounds.1.le slope_bounds.2.2 (by decide)) (sq_nonneg y)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [← mul_assoc]
  have he : 2*largeWeight*slope = smallWeight/8 := by unfold slope; field_simp; ring
  rw [he]

/-- A cubic remainder preserves both strict signs in the cones. -/
theorem signs {C δ u : ℝ} {z : Vec} (hd : 0 < δ)
    (hc : C*(δ+‖z‖) ≤ smallWeight/8)
    (he : |u - quadratic δ z| ≤ C*(δ+‖z‖)^3) :
    (‖z‖ ≤ slope*δ → u ≤ -slope*δ^2) ∧
    (δ ≤ slope*‖z‖ → slope*‖z‖^2 ≤ u) := by
  obtain ⟨hw,hw',_⟩ := weight_bounds
  have hs := slope_bounds.2.1
  have hL := large_one
  have hh : |u - quadratic δ z| ≤ smallWeight/4 * (δ^2 + ‖z‖^2) := by
    linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg (δ+‖z‖)),
      mul_nonneg hw.le (sq_nonneg (δ-‖z‖))]
  have h₀ : largeWeight+smallWeight/4 ≤ 2*largeWeight := by linarith
  have h₁ : slope ≤ 5*smallWeight/8 := by linarith
  obtain ⟨hl,hu⟩ := quadratic_bounds δ z
  constructor
  · intro hn
    have hc' := small_cone hd.le (norm_nonneg _) hn
    linarith only [hu,(abs_le.mp hh).2,hc',mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg δ)]
  · intro hn
    have hc' := small_cone (norm_nonneg _) hd.le hn
    linarith only [hl,(abs_le.mp hh).1,hc',mul_le_mul_of_nonneg_right h₀ (sq_nonneg δ),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖z‖)]

end Milton.P4.Patch.Profile
