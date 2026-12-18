import Milton.P8.Frequency

/-!
Each nonzero Fourier mode of the normalized dual field is perpendicular
to the transformed jump subspace. The projected modes of the comparison
field therefore depend on the phase indicator alone.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {p : Phase} {R : Tensor d} {H : V d}
variable {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ} {y w : Field d}

def comparison (c : Cell d) (R : Tensor d) (Z U : V d) (y : Field d) : Field d :=
  fun x => Z + extremeIndicator c x • U - R.inverse (y x)

theorem extreme_lp_vec (c : Cell d) (U : V d) :
    MemLp (fun x => extremeIndicator c x • U) 2 c.avg := by
  have he : (fun x => extremeIndicator c x • U) = c.solidᶜ.indicator (fun _ => U) := by
    funext x
    by_cases hx : x ∈ c.solidᶜ
    · simp only [extremeIndicator, indicator_of_mem hx, one_smul]
    · simp only [extremeIndicator, indicator_of_notMem hx, zero_smul]
  rw [he]
  exact MemLp.indicator c.measurable.compl (memLp_const U)

theorem comparison_lp (R : Tensor d) (Z U : V d) (hy : MemLp y 2 c.avg) :
    MemLp (comparison c R Z U y) 2 c.avg :=
  ((memLp_const Z).add (extreme_lp_vec c U)).sub (memLp_clm hy R.inverse)

theorem mode_comparison (h : WavePair c.lattice k u v a) (hk : k ≠ 0)
    (R : Tensor d) (Z U : V d) (hy : MemLp y 2 c.avg) :
    modeVec c u (comparison c R Z U y) =
      extremeCoeff c u • U - R.inverse (modeVec c u y) := by
  have he := wave_integrable h (extreme_lp_vec c U)
  have hz := wave_integrable h (memLp_const Z)
  have hi := wave_integrable h (memLp_clm hy R.inverse)
  have ha : Integrable (fun x => u x • Z + u x • (extremeIndicator c x • U)) c.avg :=
    hz.add he
  simp only [modeVec, comparison, smul_sub, smul_add]
  rw [integral_sub ha hi, integral_add hz he, integral_smul_const,
    show (∫ x, u x ∂c.avg) = 0 from h.mean_zero hk, zero_smul, zero_add,
    ← R.inverse.integral_comp_comm (wave_integrable h hy)]
  congr 1
  · simp only [smul_smul, mul_comm (u _) _, integral_smul_const, extremeCoeff]
  · simp only [map_smul]

theorem transformed_orthogonal {K : Submodule ℝ (V d)}
    (hR : pd R) {b : V d} (hb : b ∈ Kᗮ) :
    R.inverse b ∈ (K.map R.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x,hx,rfl⟩
  change ⟪R x, R.inverse b⟫_ℝ = 0
  rw [← hR.1, apply_inverse hR]
  exact (K.mem_orthogonal _).mp hb x hx

theorem projection_power (K : Submodule ℝ (V d)) (U b : V d) (r : ℝ)
    (h : K.starProjection b = r • K.starProjection U) :
    r^2 * (⟪U,U⟫_ℝ - quad Kᗮ.starProjection U) ≤ ⟪b,b⟫_ℝ := by
  have he := Submodule.starProjection_inner_eq_zero (K := K) U _ (K.starProjection_apply_mem U)
  rw [inner_sub_left, sub_eq_zero] at he
  have hn : ⟪K.starProjection b,K.starProjection b⟫_ℝ ≤ ⟪b,b⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le b) 2
  rw [quad, Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, sub_sub_cancel, he]
  rw [h, v_inner_smul_left, v_inner_smul_right] at hn
  rw [sq, mul_assoc]
  exact hn

theorem mode_comparison_bound (h : WavePair c.lattice k u v a) (hk : k ≠ 0)
    (hR : pd R) (Z U : V d) (hy : primal c p.other H y)
    {n : X d} (hen : jump p (waveVector c.lattice k) = jump p n) :
    extremeCoeff c u ^ 2 * (⟪U,U⟫_ℝ - quad (direction p R n) U) ≤
      modePower c u (comparison c R Z U y) := by
  have ho : modeVec c u y ∈ (jump p n)ᗮ := by
    rw [← hen]
    exact h.orthogonal hk hy
  apply projection_power ((jump p n).map R.toLinearMap)
  rw [mode_comparison h hk R Z U (primal_atMean hy).2.1, map_sub, map_smul,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (transformed_orthogonal hR ho), sub_zero]

theorem comparison_lower (hR : pd R) (Z U : V d) (hy : primal c p.other H y)
    {n : (Fin d → ℤ) → X d}
    (hen : ∀ k, k ≠ 0 → jump p (waveVector c.lattice k) = jump p (n k))
    {s : ℝ} (hs : HasSum (fun k => frequencyMass c k *
      (⟪U,U⟫_ℝ - quad (direction p R (n k)) U)) s) :
    s ≤ ∫ x, ⟪comparison c R Z U y x, comparison c R Z U y x⟫_ℝ ∂c.avg := by
  refine hasSum_le ?_ hs (tensor_parseval (comparison_lp R Z U (primal_atMean hy).2.1))
  intro k
  by_cases hk : k = 0
  · simp only [frequencyMass, ite_eq_left hk, zero_mul]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  · rw [frequencyMass, ite_eq_right hk, add_mul]
    exact add_le_add (mode_comparison_bound (cw_pair _ k) hk hR Z U hy (hen k hk))
      (mode_comparison_bound (sw_pair _ k) hk hR Z U hy (hen k hk))

end Milton.P8
