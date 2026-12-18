import Milton.P8.HardEnergy
import Milton.P8.Projection

/-! Uniform comparison with finite bulk on every measurable geometry.
The same estimate holds for all compatible trials before taking infima.
-/
noncomputable section
namespace Milton.P8.Hard
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {d : ℕ} {c : Cell d} {F : V d} {z : Field d} {A : Tensor d} {m K δ : ℝ}

theorem recovery (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < m) (hK : 0 < K) (hδ : 0 < δ)
    (hδ' : 2*m ≤ δ^2*K*(1-c.frac)) (hz : strain c F z) :
    ∃ w, Trial c F w ∧ cost c m w ≤ (1+δ)^2*energy c (iso d K m) z := by
  obtain ⟨v,hv,hw,ht,hb⟩ := correction hd hf hf' hz
  have hw' : Trial c F (z-v) := ⟨hw,ht⟩
  let I := ∫ x in c.solid, ‖v x‖^2 ∂c.avg
  let E := energy c (iso d K m) z
  have hI : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
  have hcv : 2*m*I ≤ δ^2*E := calc
    _ ≤ δ^2*K*(1-c.frac)*I := mul_le_mul_of_nonneg_right hδ' hI
    _ = δ^2*(K*((1-c.frac)*I)) := by ring
    _ ≤ δ^2*E := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hb hK.le).trans (bulk_cost hm hK hz)) (sq_nonneg _)
  refine ⟨_,hw',(correct_cost hm hK hδ hz hv hw').trans ?_⟩
  change (1+δ)*E + (1+δ⁻¹)*(2*m*I) ≤ (1+δ)^2*E
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hcv
    (show 0 ≤ 1+δ⁻¹ by positivity)) ((1+δ)*E))
  apply le_of_eq
  field_simp
  ring

theorem lower (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < m) (ha : response c .void (iso d K m) A) (F : V d) :
    quad A F ≤ value c m F := by
  apply (glb hd hf hf' hm F).2
  rintro _ ⟨z,hz,rfl⟩
  exact (ha.2 F).1 ⟨z,hz.1,hz.eq_energy m K⟩

theorem upper (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < m) (hK : 0 < K) (hδ : 0 < δ) (hδ' : 2*m ≤ δ^2*K*(1-c.frac))
    (ha : response c .void (iso d K m) A) (F : V d) :
    value c m F ≤ (1+δ)^2*quad A F := by
  rw [← div_le_iff₀' (show 0 < (1+δ)^2 by positivity)]
  apply (ha.2 F).2
  rintro _ ⟨z,hz,rfl⟩
  rw [div_le_iff₀' (show 0 < (1+δ)^2 by positivity)]
  obtain ⟨w,hw,hc⟩ := recovery hd hf hf' hm hK hδ hδ' hz
  exact ((glb hd hf hf' hm F).1 ⟨w,hw,rfl⟩).trans hc

theorem comparison (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < m) (hK : 0 < K) (ha : response c .void (iso d K m) A) (F : V d) :
    quad A F ≤ value c m F ∧
    value c m F ≤ (1+Real.sqrt (2*m / ((1-c.frac)*K)))^2 * quad A F := by
  have hp := sub_pos.mpr hf'
  refine ⟨lower hd hf hf' hm ha F,upper hd hf hf' hm hK (by positivity) ?_ ha F⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  exact le_of_eq (by ring)

theorem of_finite (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hm : 0 < m) {U : ℝ}
    (h : ∀ K : ℝ, 0 < K → ∀ A, response c .void (iso d K m) A → quad A F ≤ U) :
    value c m F ≤ U := by
  have hb (δ : ℝ) (hδ : 0 < δ) : value c m F ≤ (1+δ)^2*U := by
    let K := 2*m/(δ^2*(1-c.frac))
    have hp := sub_pos.mpr hf'
    have hK : 0 < K := by unfold K; positivity
    have hk : 2*m ≤ δ^2*K*(1-c.frac) := by
      unfold K
      apply le_of_eq
      field_simp
    obtain ⟨A,ha⟩ := response_exists c .void (iso_pd d hK hm)
    exact (upper hd hf hf' hm hK hδ hk ha F).trans
      (mul_le_mul_of_nonneg_left (h K hK A ha) (sq_nonneg _))
  have ht : Tendsto (fun δ : ℝ => (1+δ)^2*U) (𝓝[>] 0) (𝓝 U) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ => (1+δ)^2*U) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi (0 : ℝ))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hb)

end Milton.P8.Hard
