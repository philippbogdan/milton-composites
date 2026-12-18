import Milton.P11.Symmetry
import Milton.Common.SmoothElastic
import Milton.Common.PartialDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A smooth complementary test sequence. Vanishing in the pore is
taken at fixed geometry against each fixed Sobolev displacement.
-/

noncomputable section
namespace Milton.P11
open Milton.Elastic Milton.P8 MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

/-- Squared norm of the deviator in two dimensions. -/
def charge (F : V 2) := ⟪F,F⟫_ℝ - (trace F)^2/2

theorem charge_nonneg (F : V 2) : 0 ≤ charge F := by
  have h := trace_sq_le F
  norm_num only at h
  unfold charge
  linarith

theorem charge_eq (F : V 2) : charge F =
    (F.val (0,0)-F.val (1,1))^2/2 + 2*(F.val (0,1))^2 := by
  rw [charge, inner_eq_sum]
  simp only [trace, Fin.sum_univ_two, F.property 1 0]
  ring

theorem continuous_charge : Continuous charge := by
  have h : Continuous (fun F : V 2 => trace F) := by
    simp_rw [← eye_inner]
    exact continuous_const.inner continuous_id
  exact (continuous_id.inner continuous_id).sub ((h.pow 2).div_const 2)

theorem dev_fenchel {F : V 2} (hf : trace F = 0) (H : V 2) (q : ℝ) :
    2*q*⟪F,H⟫_ℝ - q^2 * charge H ≤ ⟪F,F⟫_ℝ := by
  let A := F + (q*trace H/2) • eye 2 + (-q) • H
  have h : 0 ≤ ⟪A,A⟫_ℝ := real_inner_self_nonneg
  unfold A at h
  simp only [inner_add_left, inner_add_right, tensor_inner_smul_left, tensor_inner_smul_right] at h
  simp only [eye_inner, inner_eye, hf, trace_eye, real_inner_comm H F] at h
  norm_num only at h
  unfold charge
  rw [real_inner_comm H F]
  linarith

variable {c : Cell 2} {F H : V 2} {z y : Field 2}

theorem integrable_charge (hy : MemLp y 2 c.avg) :
    Integrable (fun x => charge (y x)) c.avg := by
  let L := innerSL ℝ (eye 2)
  have h : MemLp (fun x => trace (y x)) 2 c.avg := by
    simp_rw [← eye_inner]
    exact memLp_clm hy L
  exact (integrable_inner hy hy).sub (h.integrable_sq.div_const 2)

theorem cost_lower (hz : Trial c F z) (hy : stress c H y) (q : ℝ) :
    2*q*(∫ x in c.solid, ⟪z x,y x⟫_ℝ ∂c.avg) - q^2*(∫ x, charge (y x) ∂c.avg) ≤
      cost c z := by
  have hm := integrable_inner hz.1.1.2.1 hy.1.2.1
  have hk := integrable_charge hy.1.2.1
  have hs : NullMeasurableSet c.solid c.avg := c.measurable
  have hm' := (hm.integrableOn (s := c.solid)).const_mul (2*q)
  have hk' := (hk.integrableOn (s := c.solid)).const_mul (q^2)
  have hle := integral_mono_measure (Measure.restrict_le_self (s := c.solid))
    (Eventually.of_forall fun x => charge_nonneg (y x)) hk
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hle (sq_nonneg q)) _) ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hm' hk']
  apply integral_mono_ae (hm'.sub hk') hz.integrable
  filter_upwards [hz.2.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem₀ hs]
    with x hx h
  exact dev_fenchel (hx h) (y x) q

/-- Pressure is uncharged on the solid. It suffices that the uniformly
bounded stresses eventually vanish at each pore point. -/
theorem stiff_of_stresses {Y : ℕ → Field 2} {K : ℝ}
    (hy : ∀ n, stress c H (Y n)) (hw : ⟪shear 1 0,H⟫_ℝ = 2)
    (hb : ∀ n x, ‖Y n x‖ ≤ K)
    (he : ∀ n, (∫ x, charge (Y n x) ∂c.avg) ≤ 49/20)
    (hv : ∀ x, x ∉ c.solid → ∀ᶠ n in atTop, Y n x = 0) :
    Stiff c := by
  refine ⟨204/125,by norm_num,?_⟩
  intro z hz
  have hm := hz.1.1.2.1
  have hi (n : ℕ) := integrable_inner hm (hy n).1.2.1
  have hs : NullMeasurableSet c.solid c.avg := c.measurable
  have hlim : Tendsto (fun n => ∫ x in c.solidᶜ, ⟪z x,Y n x⟫_ℝ ∂c.avg) atTop (𝓝 0) := by
    have hzi : Integrable (fun x => ‖z x‖ * K) (c.avg.restrict c.solidᶜ) :=
      ((hm.integrable (by norm_num)).norm.mul_const _).integrableOn
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n x => ⟪z x,Y n x⟫_ℝ) (f := fun _ => (0:ℝ))
      (fun x => ‖z x‖ * K) (fun n => (hi n).integrableOn.aestronglyMeasurable) hzi
      (fun n => Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _))) (by
          filter_upwards [ae_restrict_mem₀ hs.compl] with x hx
          apply EventuallyEq.tendsto
          filter_upwards [hv x hx] with n hn
          exact (congrArg (fun v => ⟪z x,v⟫_ℝ) hn).trans (inner_zero_right _))
    simpa using h
  have hsolid : Tendsto (fun n => ∫ x in c.solid, ⟪z x,Y n x⟫_ℝ ∂c.avg) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).sub hlim
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hi' := integral_add_compl₀ hs (hi n)
    rw [strain_stress_work hz.1 (hy n), hw] at hi'
    exact (sub_eq_of_eq_add hi'.symm)
  have h := (hsolid.const_mul (2*(4/5))).sub_const ((4/5)^2*(49/20))
  have h' : 2*(4/5:ℝ)*2 - (4/5)^2*(49/20) ≤ cost c z := by
    apply le_of_tendsto h
    filter_upwards with n
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (he n) (sq_nonneg _)) _)
      (cost_lower hz (hy n) (4/5))
  linarith

end Milton.P11
