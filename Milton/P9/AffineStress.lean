import Milton.P9.AffineGradient
import Milton.P9.AffinePeriod
import Milton.P9.Trials

/-! For y in equilibrium, its stress transform A y Aᵀ is in
equilibrium on the image lattice. The derivative transforms by A⁻¹.
The two factors cancel in the contracted index of the divergence. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds MeasureTheory
open scoped Matrix ContDiff

variable {d : ℕ} {A B : Mat d} {L : Lattice d} {y : Field d}

def pushStress (hab : A*B = 1) (y : Field d) (x : X d) : V d :=
  pullback Aᵀ (y ((physical hab).symm x))

theorem pushStress_apply (hab : A*B = 1) (y : Field d) (x : X d) :
    pushStress hab y (physical hab x) = pullback Aᵀ (y x) := by
  rw [pushStress,ContinuousLinearEquiv.symm_apply_apply]

theorem pushStress_smooth (hab : A*B = 1) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (pushStress hab y) :=
  (pullCLM Aᵀ).contDiff.comp (hy.comp (physical hab).symm.toContinuousLinearMap.contDiff)

theorem pushStress_periodic (hab : A*B = 1) (hy : periodic L y) :
    periodic (L.trans (physical hab)) (pushStress hab y) :=
  periodic_trans (physical hab) hy (pullback Aᵀ)

theorem pushStress_mean (hab : A*B = 1) (hy : Integrable y (periodMeasure L)) :
    (∫ x, pushStress hab y x ∂periodMeasure (L.trans (physical hab))) =
      pullback Aᵀ (∫ x, y x ∂periodMeasure L) := by
  rw [integral_trans]
  simp only [pushStress_apply]
  exact (pullCLM Aᵀ).integral_comp_comm hy

theorem coeff_pullback_transpose (A : Mat d) (S : V d) (i j : Fin d) :
    coeff i j (pullback Aᵀ S) = ∑ k, A i k * ∑ l, A j l * coeff k l S := by
  change mat (pullback Aᵀ S) i j = ∑ k, A i k * ∑ l, A j l * mat S k l
  rw [mat_pullback,Matrix.transpose_transpose,Matrix.mul_assoc]
  simp [Matrix.mul_apply,mul_comm]

theorem divStress_coeff (hy : ContDiff ℝ ∞ y) (x : X d) (i : Fin d) :
    divStress y x i = ∑ j, coeff i j (fderiv ℝ y x (Pi.single j 1)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : HasFDerivAt (fun u => (y u).val (i,j))
      ((coeff i j).comp (fderiv ℝ y x)) x :=
    (coeff i j).hasFDerivAt.comp x ((hy.differentiable (by simp)) x).hasFDerivAt
  rw [partialX,h.fderiv]
  rfl

theorem div_contraction (hab : A*B = 1) (D : X d →L[ℝ] V d) (i : Fin d) :
    (∑ j, coeff i j (pullback Aᵀ (D ((physical hab).symm (Pi.single j 1))))) =
      ∑ k, A i k * ∑ l, coeff k l (D (Pi.single l 1)) := by
  simp only [coeff_pullback_transpose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine congrArg (A i k * ·) (Finset.sum_congr rfl fun l _ => ?_)
  have hb : ∑ j, A j l • (Pi.single j 1 : X d) = physical hab (Pi.single l 1) := by
    funext j
    rw [physical_basis]
    simp [Finset.sum_apply,Pi.single_apply]
  have h : ∑ j, A j l • (physical hab).symm (Pi.single j 1) = Pi.single l 1 := by
    simpa only [map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] using
      congrArg (physical hab).symm hb
  rw [← h]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem div_pushStress (hab : A*B = 1) (hy : ContDiff ℝ ∞ y)
    (hd : ∀ x i, divStress y x i = 0) (x : X d) (i : Fin d) :
    divStress (pushStress hab y) x i = 0 := by
  let z := (physical hab).symm x
  have he : HasFDerivAt (pushStress hab y)
      ((pullCLM Aᵀ).comp ((fderiv ℝ y z).comp (physical hab).symm.toContinuousLinearMap)) x :=
    (pullCLM Aᵀ).hasFDerivAt.comp x (((hy.differentiable (by simp)) z).hasFDerivAt.comp x
      (physical hab).symm.toContinuousLinearMap.hasFDerivAt)
  rw [divStress_coeff (pushStress_smooth hab hy),he.fderiv]
  change (∑ j, coeff i j (pullback Aᵀ (fderiv ℝ y z ((physical hab).symm (Pi.single j 1))))) = 0
  rw [div_contraction]
  simp only [← divStress_coeff hy,hd,mul_zero,Finset.sum_const_zero]

end Milton.P9
