import Milton.P8.TraceCorrection
import Milton.P8.Dual

/-! The hard cell problem with zero trace on the solid. First compare
the exact integrands, then pass to infima on the original geometry. -/
noncomputable section
namespace Milton.P8.Hard
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {F : V d} {z v : Field d} {m K δ : ℝ}

def Trial (c : Cell d) (F : V d) (z : Field d) : Prop :=
  strain c F z ∧ (∀ᵐ x ∂c.avg, x ∈ c.solid → trace (z x) = 0)

def cost (c : Cell d) (m : ℝ) (z : Field d) : ℝ :=
  ∫ x in c.solid, 2*m*⟪z x,z x⟫_ℝ ∂c.avg

def value (c : Cell d) (m : ℝ) (F : V d) :=
  sInf {r : ℝ | ∃ z, Trial c F z ∧ r = cost c m z}

theorem nonneg_cost (c : Cell d) (hm : 0 < m) (z : Field d) : 0 ≤ cost c m z :=
  integral_nonneg (fun _ => mul_nonneg (by positivity) real_inner_self_nonneg)

theorem glb (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1) (hm : 0 < m) (F : V d) :
    IsGLB {r : ℝ | ∃ z, Trial c F z ∧ r = cost c m z} (value c m F) := by
  obtain ⟨v,_,hw,ht,_⟩ := correction hd hf hf' (strain_const c F)
  refine isGLB_csInf ⟨_,_,⟨hw,ht⟩,rfl⟩ ⟨0,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact nonneg_cost c hm w

theorem Trial.eq_energy (hz : Trial c F z) (m K : ℝ) :
    cost c m z = energy c (iso d K m) z := by
  unfold cost energy
  apply integral_congr_ae
  filter_upwards [hz.2.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem₀ (show NullMeasurableSet c.solid c.avg from c.measurable)] with x hx hs
  exact ((iso_isotropic d K m).quad_shear (hx hs)).symm

theorem soft_psd (hm : 0 < m) (d : ℕ) : psd (iso d 0 m) := by
  refine ⟨(iso_isotropic ..).1,fun F => ?_⟩
  rw [(iso_isotropic ..).2]
  by_cases hd : (d:ℝ) = 0
  · rw [hd,div_zero,sub_self,zero_mul,add_zero]
    exact mul_nonneg (by positivity) real_inner_self_nonneg
  have hp : 0 < (d:ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hd)
  have hb := sub_nonneg.mpr ((div_le_iff₀' hp).mpr (trace_sq_le F))
  convert mul_nonneg (show 0 ≤ 2*m by positivity) hb using 1
  ring

theorem pointwise (hm : 0 < m) (hK : 0 < K) (F : V d) :
    K*trace F^2 ≤ quad (iso d K m) F ∧
    quad (iso d 0 m) F ≤ quad (iso d K m) F ∧
    quad (iso d 0 m) F ≤ 2*m*‖F‖^2 := by
  have h := (soft_psd hm d).2 F
  rw [(iso_isotropic ..).2] at h
  rw [(iso_isotropic ..).2,(iso_isotropic ..).2,real_inner_self_eq_norm_sq] at *
  constructor
  · linarith
  constructor
  · linarith [mul_nonneg hK.le (sq_nonneg (trace F))]
  · linarith [mul_nonneg (show 0 ≤ 2*m/(d:ℝ) by positivity) (sq_nonneg (trace F))]

theorem young {A : Tensor d} (hA : psd A) (hδ : 0 < δ) (x y : V d) :
    quad A (x-y) ≤ (1+δ)*quad A x + (1+δ⁻¹)*quad A y := by
  have h := hA.2 (δ • x + y)
  rw [quad_add_vec hA.1,quad_smul_vec,v_inner_smul_left] at h
  rw [quad_sub_vec hA.1]
  apply le_of_mul_le_mul_left _ hδ
  field_simp
  linarith

theorem correct_cost (hm : 0 < m) (hK : 0 < K) (hδ : 0 < δ)
    (hz : strain c F z) (hv : strain c 0 v) (hw : Trial c F (z-v)) :
    cost c m (z-v) ≤ (1+δ)*energy c (iso d K m) z +
      (1+δ⁻¹)*(2*m*(∫ x in c.solid, ‖v x‖^2 ∂c.avg)) := by
  have hu := integrable_quad (iso d 0 m) hw.1.1.2.1
  have hx := integrable_quad (iso d K m) hz.1.2.1
  have hy := hv.1.2.1.norm.integrable_sq
  have hx' := (hx.const_mul (1+δ)).integrableOn (s := c.solid)
  have hy' := ((hy.const_mul (2*m)).const_mul (1+δ⁻¹)).integrableOn (s := c.solid)
  rw [hw.eq_energy m 0, energy,energy,← integral_const_mul,← integral_const_mul (2*m),
    ← integral_const_mul (1+δ⁻¹),← integral_add hx' hy']
  apply integral_mono hu.integrableOn (hx'.add hy')
  intro x
  exact (young (soft_psd hm d) hδ (z x) (v x)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pointwise hm hK _).2.1 (by positivity))
    (mul_le_mul_of_nonneg_left (pointwise hm hK _).2.2 (by positivity)))

theorem bulk_cost (hm : 0 < m) (hK : 0 < K) (hz : strain c F z) :
    K * (∫ x in c.solid, trace (z x)^2 ∂c.avg) ≤ energy c (iso d K m) z := by
  have ht : MemLp (fun x => trace (z x)) 2 c.avg := by
    simp_rw [← eye_inner]
    exact memLp_clm hz.1.2.1 (innerSL ℝ (eye d))
  rw [← integral_const_mul]
  exact integral_mono (ht.integrable_sq.const_mul K).integrableOn
    (integrable_quad _ hz.1.2.1).integrableOn (fun x => (pointwise hm hK _).1)

end Milton.P8.Hard
