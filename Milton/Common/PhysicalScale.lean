import Milton.Common.PartialDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rescaling compactly supported smooth fields in physical space
-/
noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Pointwise

variable {d : ℕ} {r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalScale (d : ℕ) (hr : 0 < r) : X d ≃ₜ X d where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr.ne' x
  right_inv x := smul_inv_smul₀ hr.ne' x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem volume_scale (hr : 0 < r) :
    (volume : Measure (X d)) = ENNReal.ofReal (r^d) •
      Measure.map (fun x : X d => r • x) volume := by
  have he : MeasurableEmbedding (fun x : X d => r • x) :=
    (physicalScale d hr).measurableEmbedding
  ext s _
  have hs : s = r • ((fun x : X d => r • x) ⁻¹' s) :=
    (image_preimage_eq s (physicalScale d hr).surjective).symm
  rw [smul_apply, smul_eq_mul, he.map_apply]
  conv_lhs => rw [hs]
  rw [Measure.addHaar_smul_of_nonneg _ hr.le]
  simp [X]

theorem integral_scale (hr : 0 < r) (f : X d → E) :
    (∫ x, f x) = (r^d) • ∫ x, f (r • x) := by
  have he : MeasurableEmbedding (fun x : X d => r • x) :=
    (physicalScale d hr).measurableEmbedding
  conv_lhs => rw [volume_scale hr]
  rw [integral_smul_measure, he.integral_map, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

theorem integral_inv_scale (hr : 0 < r) (f : X d → E) :
    (∫ x, f (r⁻¹ • x)) = (r^d) • ∫ x, f x := by
  rw [integral_scale hr (fun x => f (r⁻¹ • x))]
  simp only [inv_smul_smul₀ hr.ne']

theorem tsupport_preimage_subset {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [Zero C] {f : B → C} {g : A → B} (hg : Continuous g) :
    tsupport (fun x => f (g x)) ⊆ g ⁻¹' tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage hg)
  exact fun _ hx => subset_closure hx

theorem partialX_scale {f : X d → ℝ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (i : Fin d) (x : X d) :
    partialX i (fun y => f (r • y)) x = r * partialX i f (r • x) := by
  have ht : HasFDerivAt (fun y : X d => r • y)
      (r • ContinuousLinearMap.id ℝ (X d)) x :=
    (hasFDerivAt_id x).fun_const_smul r
  have h := (hf.differentiable (by simp) (r • x)).hasFDerivAt.comp x ht
  unfold partialX
  rw [show (fun y => f (r • y)) = f ∘ (fun y => r • y) by rfl,
    h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

theorem partialX_scale_twice {f : X d → ℝ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (i j : Fin d) (x : X d) :
    partialX i (partialX j (fun y => f (r • y))) x =
      r^2 * partialX i (partialX j f) (r • x) := by
  rw [show partialX j (fun y => f (r • y)) = fun z => r * partialX j f (r • z)
    from funext (partialX_scale hf r j)]
  have hb : ContDiff ℝ ∞ (fun z => partialX j f (r • z)) :=
    (partialX_contDiff hf j).comp (by fun_prop)
  rw [partialX_mul contDiff_const hb,
    partialX_scale (partialX_contDiff hf j), partialX_const]
  ring

end Milton.Elastic
