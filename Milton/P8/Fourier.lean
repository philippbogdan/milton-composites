import Milton.P8.FourierProjection
import Milton.P8.DualExists

/-!
Common moment bound for every measurable cell. Fourier projection gives
a lower bound for one squared norm, while support and dual attainment
evaluate the same norm exactly. The moment was fixed before the load.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {p : Phase} {R D T M : Tensor d} {y : Field d}

theorem comparison_point (hD : pd D) (hR : root D R) (Z U : V d)
    (x : X d) (hs : x ∉ c.solid → y x = 0) :
    ⟪comparison c R Z U y x, comparison c R Z U y x⟫_ℝ =
      ⟪Z,Z⟫_ℝ + extremeIndicator c x * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ) -
        2 * ⟪R.inverse Z, y x⟫_ℝ + quad D.inverse (y x) := by
  by_cases hx : x ∈ c.solid
  · have hzero : extremeIndicator c x = 0 := indicator_of_notMem (notMem_compl_iff.mpr hx) _
    have hq := root_dual_quad hD hR (R.inverse (y x))
    rw [apply_inverse hR.1] at hq
    rw [comparison, hzero, zero_smul, add_zero, zero_mul, add_zero, hq,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm Z (R.inverse (y x)), (inverse_pd hR.1).1 Z]
    ring
  · have hone : extremeIndicator c x = 1 := indicator_of_mem hx _
    rw [comparison, hone, one_smul, hs hx, map_zero, sub_zero, inner_zero_right,
      quad_at_zero, inner_add_left, inner_add_right, inner_add_right, real_inner_comm U Z]
    ring

theorem comparison_integral (hD : pd D) (hR : root D R) (Z U : V d)
    (hy : dual c p (T (R.inverse Z)) y) (he : energy c D.inverse y = quad T (R.inverse Z)) :
    (∫ x, ⟪comparison c R Z U y x, comparison c R Z U y x⟫_ℝ ∂c.avg) =
      ⟪Z,Z⟫_ℝ + (1-c.frac) * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ) - quad T (R.inverse Z) := by
  have hm := (primal_atMean hy.1).2.1
  have hcost : (∫ x, quad D.inverse (y x) ∂c.avg) = quad T (R.inverse Z) := by
    rw [← he, energy]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hy.2] with x hx h
    rw [hx h, quad_at_zero]
  have hw := integrable_inner (memLp_const (R.inverse Z)) hm
  have hi := (extreme_lp c).integrable (by norm_num)
  have hi' := hi.mul_const (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ)
  have hc : Integrable (fun _ => ⟪Z,Z⟫_ℝ) c.avg := integrable_const _
  have hc' : Integrable (fun x => ⟪Z,Z⟫_ℝ +
      extremeIndicator c x * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ)) c.avg := hc.add hi'
  have ht : Integrable (fun x => ⟪Z,Z⟫_ℝ +
      extremeIndicator c x * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ) -
      2 * ⟪R.inverse Z, y x⟫_ℝ) c.avg := hc'.sub (hw.const_mul 2)
  calc
    _ = ∫ x, (⟪Z,Z⟫_ℝ + extremeIndicator c x * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ) -
          2 * ⟪R.inverse Z, y x⟫_ℝ + quad D.inverse (y x)) ∂c.avg := by
      apply integral_congr_ae
      filter_upwards [hy.2] with x hx
      exact comparison_point hD hR Z U x hx
    _ = _ := by
      rw [integral_add ht (integrable_quad D.inverse hm),
        integral_sub hc' (hw.const_mul 2), integral_add hc hi',
        integral_const, integral_mul_const, extreme_mean, integral_const_mul,
        integral_inner (hm.integrable (by norm_num)), (primal_atMean hy.1).2.2, hcost]
      simp [quad]
      ring

theorem block_of_comparison {f : ℝ} (hf' : f < 1)
    (h : ∀ Z U, f * (1-f) * (⟪U,U⟫_ℝ - quad M U) ≤
      ⟪Z,Z⟫_ℝ + (1-f) * (2 * ⟪Z,U⟫_ℝ + ⟪U,U⟫_ℝ) - quad T (R.inverse Z)) :
    block R f M T := by
  intro Z Y
  have hp := sub_pos.mpr hf'
  obtain ⟨U,rfl⟩ : ∃ U : V d, Y = Real.sqrt (1-f) • U :=
    ⟨(Real.sqrt (1-f))⁻¹ • Y, (smul_inv_smul₀ (Real.sqrt_pos.mpr hp).ne' _).symm⟩
  rw [v_inner_smul_right, v_inner_smul_left, v_inner_smul_right, quad_smul_vec,
    Real.sq_sqrt hp.le]
  have he (a : ℝ) : Real.sqrt (1-f) * (Real.sqrt (1-f) * a) = (1-f)*a := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt hp.le]
  rw [mul_assoc (2:ℝ), he, he]
  linarith only [h Z U]

/-- One finite convex combination works for every loading and both test
vectors. No regularity of the interface or invertibility of T is assumed. -/
theorem common_moment (hd : dimOK d) (hD : pd D) (hR : root D R)
    (hr : response c p D T) (hf : 0 < c.frac) (hf' : c.frac < 1) :
    ∃ M ∈ moments p R, block R c.frac M T := by
  obtain ⟨n,M,hM,hen,hs⟩ := frequency_moment hd p hR.1 hf hf'
  refine ⟨M,hM,block_of_comparison hf' ?_⟩
  intro Z U
  obtain ⟨y,hy,he⟩ := dual_exists hD hr (R.inverse Z)
  exact (comparison_lower hR.1 Z U hy.1 hen (hs U)).trans_eq
    (comparison_integral hD hR Z U hy he)

theorem response_test (hd : dimOK d) (hD : pd D)
    (hr : response c p D T) (hf : 0 < c.frac) (hf' : c.frac < 1) :
    test p D c.frac T := by
  obtain ⟨R,hR⟩ := root_exists hD
  obtain ⟨M,hM,hb⟩ := common_moment hd hD hR hr hf hf'
  exact ⟨response_psd hD hr,R,M,hR,hM,hb⟩

end Milton.P8
