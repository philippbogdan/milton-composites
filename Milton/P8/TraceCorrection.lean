import Milton.P8.DivergenceLift

/-!
# Correcting a scalar trace on one phase

Use the mean in the void to balance the integral. The resulting
change of compatible strain has squared norm controlled uniformly
over all solids at the given volume fraction.
-/

noncomputable section
namespace Milton.P8.Hard
open Milton.Elastic MeasureTheory Set
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {u : X d → ℝ} {z : Field d} {F : V d}

theorem mean_square (hf : 0 < c.frac) (hu : MemLp u 2 c.avg) :
    (∫ x in c.solid, u x ∂c.avg)^2 ≤ c.frac * ∫ x in c.solid, u x ^ 2 ∂c.avg := by
  let a := ∫ x in c.solid, u x ∂c.avg
  let f := c.frac
  have h0 : 0 ≤ ∫ x in c.solid, (f*u x - a)^2 ∂c.avg :=
    integral_nonneg (fun x => sq_nonneg _)
  have hu' := (hu.integrable (by norm_num)).integrableOn (s := c.solid)
  have hv := hu.integrable_sq.integrableOn (s := c.solid)
  have he (x) : (f*u x - a)^2 = f^2 * (u x)^2 - 2*f*a*u x + a^2 := by ring
  simp_rw [he] at h0
  have hi : Integrable (fun x => f^2 * u x ^ 2 - 2*f*a*u x) (c.avg.restrict c.solid) :=
    (hv.const_mul _).sub (hu'.const_mul _)
  rw [integral_add hi (integrable_const _),
    integral_sub (hv.const_mul _) (hu'.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul] at h0
  change 0 ≤ f^2 * _ - 2*f*a*a + f*a^2 at h0
  change a^2 ≤ f * _
  apply le_of_mul_le_mul_left _ hf
  change f * a^2 ≤ f * (f * _)
  linarith

theorem extend (hf : 0 < c.frac) (hf' : c.frac < 1) (hu : MemLp u 2 c.avg) :
    ∃ g : X d → ℝ, MemLp g 2 c.avg ∧ (∫ x, g x ∂c.avg) = 0 ∧
      (∀ x ∈ c.solid, g x = u x) ∧
      (1-c.frac) * (∫ x, (g x)^2 ∂c.avg) ≤ ∫ x in c.solid, (u x)^2 ∂c.avg := by
  let a := ∫ x in c.solid, u x ∂c.avg
  let b := a / (1-c.frac)
  let g := c.solid.indicator u - c.solidᶜ.indicator (fun _ => b)
  have h1 : MemLp (c.solid.indicator u) 2 c.avg := MemLp.indicator c.measurable hu
  have h2 : MemLp (c.solidᶜ.indicator fun _ => b) 2 c.avg :=
    MemLp.indicator c.measurable.compl (memLp_const b)
  have hc : c.avg.real c.solidᶜ = 1-c.frac := by
    rw [measureReal_compl₀ (μ := c.avg) c.measurable,probReal_univ]; rfl
  have hp := sub_pos.mpr hf'
  have hb : (1-c.frac)*b = a := mul_div_cancel₀ _ hp.ne'
  refine ⟨g,h1.sub h2,?_,?_,?_⟩
  · simp only [g,Pi.sub_apply]
    rw [integral_sub (h1.integrable (by norm_num)) (h2.integrable (by norm_num)),
      integral_indicator₀ (μ := c.avg) c.measurable,integral_indicator₀ (μ := c.avg) c.measurable.compl,
      setIntegral_const, smul_eq_mul,hc,hb]
    exact sub_self _
  · intro x hx
    simp [g,hx]
  · have he (x) : g x ^ 2 = c.solid.indicator (fun y => (u y)^2) x +
        c.solidᶜ.indicator (fun _ => b^2) x := by
      by_cases hx : x ∈ c.solid <;> simp [g,hx]
    simp_rw [he]
    rw [integral_add (hu.integrable_sq.indicator₀ c.measurable)
        ((integrable_const _).indicator₀ c.measurable.compl),
      integral_indicator₀ (μ := c.avg) c.measurable,integral_indicator₀ (μ := c.avg) c.measurable.compl,
      setIntegral_const,smul_eq_mul,hc]
    have ha : a^2 ≤ _ := mean_square hf hu
    have he' : (1-c.frac)*((1-c.frac)*b^2) = a^2 := by rw [← hb]; ring
    linarith

theorem correction (hd : 2 ≤ d) (hf : 0 < c.frac) (hf' : c.frac < 1)
    (hz : strain c F z) :
    ∃ v, strain c 0 v ∧ strain c F (z-v) ∧
      (∀ᵐ x ∂c.avg, x ∈ c.solid → trace ((z-v) x) = 0) ∧
      (1-c.frac) * (∫ x in c.solid, ‖v x‖^2 ∂c.avg) ≤
        ∫ x in c.solid, trace (z x)^2 ∂c.avg := by
  have ht : MemLp (fun x => trace (z x)) 2 c.avg := by
    simp_rw [← eye_inner]
    exact memLp_clm hz.1.2.1 (innerSL ℝ (eye d))
  obtain ⟨g,hg,hm,he,hb⟩ := extend hf hf' ht
  obtain ⟨v,hv,htr,hn⟩ := divergence_lift hd c g hg hm
  refine ⟨v,hv,?_,?_,?_⟩
  · have h := primal_sub (p := .void) hz hv
    rw [sub_zero] at h
    exact h
  · filter_upwards [htr] with x hx hs
    rw [Pi.sub_apply,← eye_inner,inner_sub_right,eye_inner,eye_inner,hx,he x hs,sub_self]
  · rw [← hn] at hb
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hv.1.2.1.norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (sub_nonneg.mpr hf'.le)

end Milton.P8.Hard
