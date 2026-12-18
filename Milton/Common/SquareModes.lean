import Milton.Common.Square
import Milton.Common.RealModes

/-! The axis projections are the centered column and row fractions.
The complementary factors have zero mean in the other coordinate. -/
noncomputable section
namespace Milton.Square
open Milton.Transport MeasureTheory UnitAddTorus
open scoped Milton.Transport InnerProductSpace

private def coeff (u : UnitAddCircle → ℝ) (j : ℤ) : ℂ :=
  fourierCoeff (fun x => (u x : ℂ)) j

private theorem coeff_sep {f : H 2} (u w : UnitAddCircle → ℝ)
    (h : ∀ᵐ x : T 2, f x = u (x 0) * w (x 1)) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x => (f x : ℂ)) k = coeff u (k 0) * coeff w (k 1) := by
  refine Eq.trans ?_ (integral_pair
    (fun x => fourier (-k 0) x * (u x : ℂ)) (fun x => fourier (-k 1) x * (w x : ℂ)))
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change (∏ i, fourier ((-k) i) (x i)) * (f x : ℂ) = _
  rw [Fin.prod_univ_two, hx, Complex.ofReal_mul]
  simp only [Pi.neg_apply]
  ring

private theorem coeff_zero (u : UnitAddCircle → ℝ) :
    coeff u 0 = Complex.ofReal (∫ x, u x) := by
  change (∫ x : UnitAddCircle, fourier (-(0 : ℤ)) x * (u x : ℂ)) = _
  simp only [neg_zero, fourier_zero, one_mul, integral_complex_ofReal]

private theorem coeff_one {j : ℤ} (h : j ≠ 0) : coeff (fun _ => 1) j = 0 := by
  unfold coeff
  rw [fourierCoeff_const, Pi.single_eq_of_ne h]

private theorem center_zero (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    coeff (fun x => b * (bit a x - a)) 0 = 0 := by
  have hi : Integrable (bit a) volume :=
    (integrable_const (1 : ℝ)).indicator (measurable_cut a)
  rw [coeff_zero, integral_const_mul, integral_sub hi (integrable_const a),
    integral_bit ha ha']
  simp

private theorem sub_zero_bit (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    coeff (fun x => bit a x - a) 0 = 0 := by
  simpa using center_zero a 1 ha ha'

private theorem mode_eq_zero (f : H 2) (k : Fin 2 → ℤ) (b : Bool)
    (h : mFourierCoeff (fun x => (f x : ℂ)) k = 0) : ⟪f, mode k b⟫_ℝ = 0 := by
  rw [coeff_real] at h
  cases b
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

theorem A_mode (k : Fin 2 → ℤ) (b : Bool) (h : k 1 ≠ 0 ∨ k = 0) :
    ⟪A, mode k b⟫_ℝ = 0 := by
  apply mode_eq_zero
  rw [coeff_sep (fun x => 3/5 * (bit (2/5) x - 2/5)) (fun _ => 1)]
  · rcases h with h | rfl
    · rw [coeff_one h, mul_zero]
    · rw [Pi.zero_apply, center_zero _ _ (by norm_num) (by norm_num), zero_mul]
  · filter_upwards [coe_A, coe_U] with x ha hu
    rw [ha, hu, mul_one]

theorem B_mode (k : Fin 2 → ℤ) (b : Bool) (h : k 0 ≠ 0 ∨ k = 0) :
    ⟪B, mode k b⟫_ℝ = 0 := by
  apply mode_eq_zero
  rw [coeff_sep (fun _ => 1) (fun x => 1/5 * (bit (1/5) x - 1/5))]
  · rcases h with h | rfl
    · rw [coeff_one h, zero_mul]
    · simp only [Pi.zero_apply, center_zero _ _ (by norm_num : (0:ℝ) ≤ 1/5)
        (by norm_num), mul_zero]
  · filter_upwards [coe_B, coe_W] with x hb hw
    rw [hb, hw, one_mul]

private theorem residual (g : H 2) :
    ∀ᵐ x : T 2, (chi - Lp.const 2 volume ((11:ℝ)/25) - g : H 2) x =
      (U x + W x - 2*U x*W x) - 11/25 - g x := by
  filter_upwards [ae, Lp.coeFn_const 2 (volume : Measure (T 2)) ((11:ℝ)/25),
    Lp.coeFn_sub chi (Lp.const 2 volume ((11:ℝ)/25)),
    Lp.coeFn_sub (chi - Lp.const 2 volume ((11:ℝ)/25)) g] with x h hc h₁ h₂
  simp only [h₂, Pi.sub_apply, h₁, hc, Function.const_apply, h.2.2.2.2.1]

theorem chi_sub_A_mode (k : Fin 2 → ℤ) (b : Bool) (h : k 1 = 0) :
    ⟪chi - Lp.const 2 volume ((11:ℝ)/25) - A, mode k b⟫_ℝ = 0 := by
  apply mode_eq_zero
  rw [coeff_sep (fun x => 1-2*bit (2/5) x) (fun x => bit (1/5) x - 1/5)]
  · rw [h, sub_zero_bit _ (by norm_num) (by norm_num), mul_zero]
  · filter_upwards [residual A, coe_A, coe_U, coe_W] with x he ha hu hw
    rw [he, ha, hu, hw]
    ring

theorem chi_sub_B_mode (k : Fin 2 → ℤ) (b : Bool) (h : k 0 = 0) :
    ⟪chi - Lp.const 2 volume ((11:ℝ)/25) - B, mode k b⟫_ℝ = 0 := by
  apply mode_eq_zero
  rw [coeff_sep (fun x => bit (2/5) x - 2/5) (fun x => 1-2*bit (1/5) x)]
  · rw [h, sub_zero_bit _ (by norm_num) (by norm_num), zero_mul]
  · filter_upwards [residual B, coe_B, coe_U, coe_W] with x he hb hu hw
    rw [he, hb, hu, hw]
    ring

end Milton.Square
