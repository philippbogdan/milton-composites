import Milton.P8.Frequency

/-! Parseval paired with an arbitrary constant tensor on a physical
lattice. The tensor need not have a sign. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {k : Fin d → ℤ} {u v : X d → ℝ} {a : ℝ}
    {z y : Field d} {F : V d}

theorem modeVec_add (h : WavePair c.lattice k u v a)
    (hz : MemLp z 2 c.avg) (hy : MemLp y 2 c.avg) :
    modeVec c u (z+y) = modeVec c u z + modeVec c u y := by
  simp only [modeVec,Pi.add_apply,smul_add]
  exact integral_add (wave_integrable h hz) (wave_integrable h hy)

theorem modeVec_apply (h : WavePair c.lattice k u v a) (D : Tensor d)
    (hz : MemLp z 2 c.avg) : modeVec c u (fun x => D (z x)) = D (modeVec c u z) := by
  rw [modeVec,modeVec,← D.integral_comp_comm (wave_integrable h hz)]
  simp only [map_smul]

private theorem modePower_add (h : WavePair c.lattice k u v a)
    (hz : MemLp z 2 c.avg) (hy : MemLp y 2 c.avg) :
    modePower c u (z+y) = modePower c u z + modePower c u y +
      2 * ⟪modeVec c u z,modeVec c u y⟫_ℝ := by
  simp only [modePower,modeVec_add h hz hy,inner_add_left,inner_add_right,
    real_inner_comm (modeVec c u y) (modeVec c u z)]
  ring

theorem paired_parseval (hz : MemLp z 2 c.avg) (hy : MemLp y 2 c.avg) :
    HasSum (fun k => ⟪modeVec c (cw c.lattice k) z,modeVec c (cw c.lattice k) y⟫_ℝ +
      ⟪modeVec c (sw c.lattice k) z,modeVec c (sw c.lattice k) y⟫_ℝ)
      (∫ x, ⟪z x,y x⟫_ℝ ∂c.avg) := by
  have ha := (((tensor_parseval (hz.add hy)).sub (tensor_parseval hz)).sub
    (tensor_parseval hy)).mul_right (1/2)
  have hi : (∫ x, ⟪z x,y x⟫_ℝ ∂c.avg) =
      (((∫ x, ⟪(z+y) x,(z+y) x⟫_ℝ ∂c.avg) - ∫ x, ⟪z x,z x⟫_ℝ ∂c.avg) -
        ∫ x, ⟪y x,y x⟫_ℝ ∂c.avg) * (1/2) := by
    have ha' := integrable_inner (hz.add hy) (hz.add hy)
    have hb := integrable_inner hz hz
    erw [← integral_sub ha' hb,← integral_sub (ha'.sub hb) (integrable_inner hy hy),
      ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.add_apply,Pi.sub_apply,inner_add_right,inner_add_left,real_inner_comm (y x) (z x)]
    ring
  rw [hi]
  refine ha.congr_fun fun k => ?_
  rw [modePower_add (cw_pair _ k) hz hy,modePower_add (sw_pair _ k) hz hy]
  ring

theorem quad_parseval (D : Tensor d) (hz : MemLp z 2 c.avg) :
    HasSum (fun k => quad D (modeVec c (cw c.lattice k) z) +
      quad D (modeVec c (sw c.lattice k) z)) (∫ x, quad D (z x) ∂c.avg) := by
  refine (paired_parseval hz (memLp_clm hz D)).congr_fun fun k => ?_
  rw [modeVec_apply (cw_pair _ k) D hz,modeVec_apply (sw_pair _ k) D hz]
  rfl

theorem quad_parseval_fluctuation (D : Tensor d) (hz : atMean c F z) :
    HasSum (fun k => if k = 0 then 0 else quad D (modeVec c (cw c.lattice k) z) +
      quad D (modeVec c (sw c.lattice k) z))
      ((∫ x, quad D (z x) ∂c.avg) - quad D F) := by
  refine ((quad_parseval D hz.2.1).sub (hasSum_ite_eq (0 : Fin d → ℤ) (quad D F))).congr_fun ?_
  intro k
  by_cases hk : k = 0
  · subst k
    simp [modeVec,cw,sw,wave,hz.2.2,quad_at_zero]
  · simp only [hk,ite_false,sub_zero]

end Milton.P8
