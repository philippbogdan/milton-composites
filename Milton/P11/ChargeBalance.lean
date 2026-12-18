import Milton.P11.Stress
import Milton.P8.PlanarPenalty
import Milton.P8.DualRange
import Milton.P8.Isotropic

/-!
# Transfer of the planar complementary problem

The normalized reference solid has bulk and shear one. At a prescribed
trace-free mean the average determinant is fixed by equilibrium.
This identifies the stress minimizing the squared deviator with the
one minimizing the full complementary energy.
-/

noncomputable section
namespace Milton.P11.Transfer
open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped InnerProductSpace

variable {c : Cell 2} {F H : V 2} {y : Field 2} {t s K : ℝ}

def reference := iso 2 1 1

theorem pd_reference : pd reference := iso_pd _ one_pos one_pos

theorem quad_reference (H : V 2) : quad reference.inverse H = ⟪H,H⟫_ℝ/2 := by
  rw [reference,(isotropic_inverse (by decide : 0 < 2) (iso_isotropic ..) one_pos one_pos).2]
  norm_num
  ring

theorem quad_cofactor (H : V 2) : quad Sheet.J H = trace H ^ 2 - ⟪H,H⟫_ℝ := by
  rw [quad,Sheet.J_apply,inner_sub_right,tensor_inner_smul_right,inner_eye,sq]

theorem dual_integral (hy : dual c .void H y) (D : Tensor 2) :
    energy c D y = ∫ x, quad D (y x) ∂c.avg := by
  rw [energy,← integral_indicator₀ (μ := c.avg) c.measurable]
  apply integral_congr_ae
  filter_upwards [hy.2] with x hx
  by_cases h : x ∈ c.solid
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,hx h,quad_at_zero]

theorem charge_balance (hy : dual c .void H y) :
    (∫ x, charge (y x) ∂c.avg) = energy c reference.inverse y - quad Sheet.J H / 2 := by
  have hy' : stress c H y := hy.1
  rw [← Sheet.stress_balance hy',Sheet.whole,dual_integral hy,← integral_div,
    ← integral_sub (integrable_quad _ hy'.1.2.1) ((integrable_quad _ hy'.1.2.1).div_const _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change charge (y x) = quad reference.inverse (y x) - quad Sheet.J (y x)/2
    rw [charge,quad_reference,quad_cofactor]; ring)

theorem pressure_cost (hK : 0 < K) (hy : dual c .void H y) :
    (∫ x, charge (y x) ∂c.avg) / 2 ≤ energy c (iso 2 K 1).inverse y := by
  have hy' : stress c H y := hy.1
  rw [dual_integral hy,← integral_div]
  refine integral_mono ((integrable_charge hy'.1.2.1).div_const _) (integrable_quad _ hy'.1.2.1)
    (fun x => ?_)
  rw [charge,(isotropic_inverse (by decide : 0 < 2) (iso_isotropic ..) hK one_pos).2]
  norm_num
  have hi : 0 ≤ 1 / (4*K) * trace (y x)^2 := by positivity
  norm_num at hi
  linarith

theorem trace_zero (h : response c .void reference (iso 2 0 t)) (hy : dual c .void H y) :
    trace H = 0 := by
  rw [← eye_inner]
  apply dual_kernel_orthogonal pd_reference h hy
  rw [(iso_isotropic ..).apply_eye,mul_zero,zero_smul]

theorem preimage (ht : 0 < t) (hH : trace H = 0) :
    ∃ E, iso 2 0 t E = H ∧ quad (iso 2 0 t) E = ⟪H,H⟫_ℝ/(2*t) := by
  have hp : 0 < 2*t := by positivity
  have he : iso 2 0 t ((2*t)⁻¹ • H) = H := by
    rw [map_smul,(iso_isotropic ..).apply_shear hH,inv_smul_smul₀ hp.ne']
  exact ⟨_,he,by rw [quad,he,tensor_inner_smul_left,div_eq_inv_mul]⟩

theorem least (h : response c .void reference (iso 2 0 t)) (ht : 0 < t)
    (hs : 0 < s) (he : s*(1+t) = 2*t) (hH : trace H = 0) :
    IsLeast {r : ℝ | ∃ y, dual c .void H y ∧ r = ∫ x, charge (y x) ∂c.avg}
      (⟪H,H⟫_ℝ/s) := by
  obtain ⟨E,hE,hq⟩ := preimage ht hH
  have hl := dual_least pd_reference h E
  rw [hE,hq] at hl
  have hv : ⟪H,H⟫_ℝ/s = ⟪H,H⟫_ℝ/(2*t) - quad Sheet.J H/2 := by
    rw [quad_cofactor,hH]
    field_simp
    linear_combination -⟪H,H⟫_ℝ * he
  rw [hv]
  constructor
  · obtain ⟨y,hy,hy'⟩ := hl.1
    exact ⟨y,hy,by rw [charge_balance hy,hy']⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [charge_balance hy]
    exact sub_le_sub_right (hl.2 ⟨y,hy,rfl⟩) _

end Milton.P11.Transfer
