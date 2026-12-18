import Milton.Common.ElasticCoeff
import Milton.P8.Work
import Milton.Common.Periodic.Measure
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Periodic smooth test fields

Differentiating the mean under translations gives integration by parts
on a whole physical period for every lattice. This gives compatible
displacements and allows a classical divergence calculation to certify
stress equilibrium against all weak displacements.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set Filter Topology Milton.P8
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {L : Lattice d} {w : X d → X d}

theorem integral_fderiv_periodic {f : X d → ℝ} (hs : ContDiff ℝ 1 f)
    (hp : periodic L f) (u : X d) :
    (∫ x, fderiv ℝ f x u ∂periodMeasure L) = 0 := by
  let A := L '' Icc (0 : X d) (fun _ => (1 : ℝ))
  let B := Metric.closedBall (0 : X d) 1
  have hA : IsCompact A := isCompact_Icc.image L.continuous
  have hB : IsCompact B := isCompact_closedBall _ _
  have hdf := hs.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (hA.prod hB).exists_bound_of_continuousOn
    (hdf.comp (continuous_fst.add continuous_snd)).continuousOn
  have hi := integrable_period_continuous L hs.continuous
  have hId := integrable_period_continuous L hdf
  have hd : HasFDerivAt (fun a => ∫ x, f (x + a) ∂periodMeasure L)
      (∫ x, fderiv ℝ f x ∂periodMeasure L) (0 : X d) := by
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (F := fun (a x : X d) => f (x+a))
      (F' := fun (a x : X d) => fderiv ℝ f (x+a)) (bound := fun _ => C)
      (μ := periodMeasure L) (s := B) (x₀ := 0)
      (Metric.closedBall_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun a =>
        (hs.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      (by simpa using hi) (by simpa using hId.aestronglyMeasurable)
      ((ae_period_cell L).mono fun x hx a ha => hC (x,a) ⟨hx,ha⟩)
      (integrable_period_continuous L continuous_const)
      (Eventually.of_forall fun x a _ =>
        ((hs.differentiable one_ne_zero) (x+a)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).const_add x))
    simpa using h
  have he : (fun a => ∫ x, f (x+a) ∂periodMeasure L) =
      (fun _ : X d => ∫ x, f x ∂periodMeasure L) := funext (integral_add_periodic hp hi)
  rw [he] at hd
  rw [← ContinuousLinearMap.integral_apply hId u, hd.unique (hasFDerivAt_const _ _)]
  rfl

theorem integral_fderiv_mul_periodic {f g : X d → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (pf : periodic L f) (pg : periodic L g) (u : X d) :
    (∫ x, fderiv ℝ f x u * g x ∂periodMeasure L) =
      -(∫ x, f x * fderiv ℝ g x u ∂periodMeasure L) := by
  have hp : periodic L (f * g) := by
    intro n x
    simp only [Pi.mul_apply, pf n x, pg n x]
  have he : ContDiff ℝ 1 (f * g) := hf.mul hg
  have h := integral_fderiv_periodic he hp u
  have hi := integrable_period_continuous L
    (((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))).mul hg.continuous)
  have hj := integrable_period_continuous L
    (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))))
  apply eq_neg_of_add_eq_zero_left
  change Integrable (fun x => fderiv ℝ f x u * g x) _ at hi
  change Integrable (fun x => f x * fderiv ℝ g x u) _ at hj
  rw [← integral_add hi hj, ← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_mul ((hf.differentiable one_ne_zero) x) ((hg.differentiable one_ne_zero) x),
    add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem weakGradient_smooth (c : Cell d) (hs : ContDiff ℝ 1 w)
    (hp : periodic c.lattice w) : weakGradient c w (jac w) := by
  refine ⟨hp, periodic_jac hs hp, memLp_period_continuous _ hs.continuous,
    memLp_period_continuous _ (continuous_jac hs), ?_⟩
  intro φ hsφ hpφ i j
  simp only [jac_entry hs]
  exact integral_fderiv_mul_periodic (contDiff_pi.mp hs i) (hsφ.of_le (by simp))
    (fun n x => congrFun (hp n x) i) hpφ _

theorem strain_smooth (c : Cell d) (F : V d) (hs : ContDiff ℝ 1 w)
    (hp : periodic c.lattice w) :
    strain c F (fun x => F + sym (jac w x)) := by
  have hw := weakGradient_smooth c hs hp
  have hG := hw.2.2.2.1
  have hm := memLp_sym hG
  refine ⟨⟨fun n x => congrArg (fun G => F + sym G) (hw.2.1 n x),
    (memLp_const F).add hm, ?_⟩, w, jac w, hw, Eventually.of_forall fun _ => rfl⟩
  rw [integral_add (integrable_const F) (hm.integrable (by norm_num))]
  change (∫ _x, F ∂c.avg) + (∫ x, symMap d (jac w x) ∂c.avg) = _
  rw [(symMap d).integral_comp_comm (hG.integrable (by norm_num)), weakGradient_mean hw]
  simp

end Milton.Elastic
