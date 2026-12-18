import Milton.P9.AffineAlgebra
import Milton.Common.PartialDeriv

/-! Pulling a displacement back along x ↦ Ax includes a factor Aᵀ.
The resulting congruence commutes with taking the symmetric part. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.Bounds
open scoped Matrix ContDiff

variable {d : ℕ} {A B : Mat d}

def mulVecCL (A : Mat d) : X d →L[ℝ] X d := A.mulVecLin.toContinuousLinearMap

theorem mulVecCL_apply (A : Mat d) (v : X d) : mulVecCL A v = A *ᵥ v := rfl

theorem mulVecCL_transpose (A : Mat d) (v : X d) (i : Fin d) :
    mulVecCL Aᵀ v i = ∑ k, A k i * v k := rfl

def congrGrad (A : Mat d) (G : Array₂ d) : Array₂ d :=
  fun i j => (Aᵀ * (Matrix.of G * A)) i j

theorem congrGrad_apply (A : Mat d) (G : Array₂ d) (i j : Fin d) :
    congrGrad A G i j = ∑ k, A k i * ∑ l, A l j * G k l := by
  simp [congrGrad,Matrix.mul_apply,mul_comm]

def congrGradCL (A : Mat d) : Array₂ d →L[ℝ] Array₂ d :=
  LinearMap.toContinuousLinearMap {
    toFun := congrGrad A
    map_add' := by
      intro G K
      funext i j
      simp only [congrGrad_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a G
      funext i j
      simp only [congrGrad_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  }

theorem sym_congrGrad (A : Mat d) (G : Array₂ d) :
    sym (congrGrad A G) = pullback A (sym G) := by
  apply mat_injective
  have h (U : Array₂ d) : mat (sym U) = (2⁻¹ : ℝ) • (Matrix.of U + (Matrix.of U)ᵀ) := by
    ext i j
    change (U i j + U j i) / 2 = 2⁻¹ * (U i j + U j i)
    ring
  have he : Matrix.of (congrGrad A G) = Aᵀ * (Matrix.of G * A) := rfl
  rw [mat_pullback,h,h,he,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

def pullDisp (A : Mat d) (w : X d → X d) (x : X d) : X d :=
  mulVecCL Aᵀ (w (mulVecCL A x))

theorem pullDisp_smooth (A : Mat d) {w : X d → X d} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (pullDisp A w) :=
  (mulVecCL Aᵀ).contDiff.comp (hw.comp (mulVecCL A).contDiff)

theorem jac_pullDisp (hab : A*B = 1) {w : X d → X d} (hw : ContDiff ℝ ∞ w) (x : X d) :
    jac (pullDisp A w) x = congrGrad A (jac w (physical hab x)) := by
  have hd : HasFDerivAt (pullDisp A w) ((mulVecCL Aᵀ).comp
      ((fderiv ℝ w (physical hab x)).comp (mulVecCL A))) x :=
    (mulVecCL Aᵀ).hasFDerivAt.comp x
      (((hw.differentiable (by simp)) (physical hab x)).hasFDerivAt.comp x
        (mulVecCL A).hasFDerivAt)
  funext i j
  rw [congrGrad_apply]
  unfold jac
  rw [hd.fderiv]
  change mulVecCL Aᵀ (fderiv ℝ w (physical hab x) (physical hab (Pi.single j 1))) i = _
  rw [mulVecCL_transpose]
  refine Finset.sum_congr rfl fun k _ => congrArg (A k i * ·) ?_
  have hc : ContDiff ℝ 1 w := hw.of_le (by simp)
  have he (v : X d) : fderiv ℝ w (physical hab x) v k =
      fderiv ℝ (fun u => w u k) (physical hab x) v := by
    let ev : X d →L[ℝ] ℝ := ContinuousLinearMap.proj k
    have ht : HasFDerivAt (fun u => w u k) (ev.comp (fderiv ℝ w (physical hab x))) (physical hab x) :=
      ev.hasFDerivAt.comp _ ((hc.differentiable one_ne_zero) _).hasFDerivAt
    rw [ht.fderiv]
    rfl
  rw [he, fderiv_eq_sum_partialX]
  exact Finset.sum_congr rfl fun l _ => by rw [physical_basis,he]; rfl

end Milton.P9
