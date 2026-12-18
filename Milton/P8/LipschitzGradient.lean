import Milton.Common.SmoothElastic
import Mathlib.Analysis.Calculus.Rademacher

/-!
Lipschitz extensions give genuine periodic weak gradients. Rademacher and
differentiation of translated integrals apply in physical coordinates.
The derivative representative is exactly periodic, even at points where
the Fréchet derivative defaults to zero.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped NNReal ContDiff

variable {d : ℕ} {L : Lattice d} {c : Cell d} {w : X d → X d} {K : ℝ≥0}

theorem average_ac (L : Lattice d) : periodMeasure L ≪ volume := by
  intro s hs
  have he : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [periodMeasure,he.map_apply]
  apply Measure.absolutelyContinuous_restrict
  have hi : L ⁻¹' s = L.symm '' s := by
    ext x
    exact ⟨fun h => ⟨L x,h,L.symm_apply_apply _⟩, by
      rintro ⟨y,hy,rfl⟩
      simpa⟩
  rw [hi,Measure.addHaar_image_continuousLinearEquiv,hs,mul_zero]

theorem periodic_jac_univ (hp : periodic L w) : periodic L (jac w) := by
  intro n x
  unfold jac
  rw [← fderiv_comp_add_right]
  have he : (fun y => w (y + L (fun i => ↑(n i)))) = w := funext (hp n)
  rw [he]

theorem measurable_jac (w : X d → X d) : Measurable (jac w) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have h : Continuous (fun f : X d →L[ℝ] X d => f (Pi.single j 1) i) :=
    (continuous_apply i).comp (continuous_id.clm_apply continuous_const)
  exact h.measurable.comp (measurable_fderiv ℝ w)

theorem jac_norm_le (hw : LipschitzWith K w) (x : X d) : ‖jac w x‖ ≤ K := by
  have hb : ‖fderiv ℝ w x‖ ≤ (K : ℝ) := by
    by_cases hx : DifferentiableAt ℝ w x
    · exact hx.hasFDerivAt.le_of_lipschitz hw
    · rw [fderiv_zero_of_not_differentiableAt hx, norm_zero]
      exact K.2
  refine (pi_norm_le_iff_of_nonneg K.2).mpr fun i =>
    (pi_norm_le_iff_of_nonneg K.2).mpr fun j => ?_
  have hj : ‖(Pi.single j (1 : ℝ) : X d)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
    by_cases h : l = j <;> simp [h]
  exact (norm_le_pi_norm (fderiv ℝ w x (Pi.single j 1)) i).trans
    (((fderiv ℝ w x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hj).trans hb))

theorem jac_lipschitz_mem (c : Cell d) (hw : LipschitzWith K w) : MemLp (jac w) 2 c.avg :=
  MemLp.of_bound (measurable_jac w).aestronglyMeasurable K
    (Eventually.of_forall (jac_norm_le hw))

theorem integral_fderiv_locally_lipschitz {f : X d → ℝ}
    (hf : Continuous f) (hp : periodic L f)
    (hd : ∀ᵐ x ∂periodMeasure L, DifferentiableAt ℝ f x)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂periodMeasure L, ∀ a ∈ Metric.closedBall (0 : X d) 1,
      ‖f (x+a) - f x‖ ≤ C * ‖a‖) (u : X d) :
    (∫ x, fderiv ℝ f x u ∂periodMeasure L) = 0 := by
  obtain ⟨C,hC⟩ := hb
  let B := Metric.closedBall (0 : X d) 1
  have hi := integrable_period_continuous L hf
  have hl := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (𝕜 := ℝ) (F := fun (a x : X d) => f (x+a))
    (F' := fderiv ℝ f) (bound := fun _ => C)
    (μ := periodMeasure L) (s := B) (x₀ := 0)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
    (fun _ _ => (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hi) (measurable_fderiv ℝ f).aestronglyMeasurable
    (hC.mono fun x hx a ha => by simpa using hx a ha)
    (integrable_period_continuous L continuous_const)
    (hd.mono fun x hx => by
      have hx' : DifferentiableAt ℝ f (x + 0) := by simpa using hx
      simpa only [add_zero] using!
        hx'.hasFDerivAt.comp (0 : X d) ((hasFDerivAt_id (0 : X d)).const_add x))
  have he : (fun a => ∫ x, f (x+a) ∂periodMeasure L) =
      (fun _ : X d => ∫ x, f x ∂periodMeasure L) := funext (integral_add_periodic hp hi)
  rw [he] at hl
  rw [← ContinuousLinearMap.integral_apply hl.1 u,hl.2.unique (hasFDerivAt_const _ _)]
  rfl

open scoped Pointwise in
theorem local_product_bound {f g : X d → ℝ} (hf : LipschitzWith K f)
    (hg : ContDiff ℝ 1 g) (L : Lattice d) :
    ∃ C : ℝ, ∀ᵐ x ∂periodMeasure L, ∀ a ∈ Metric.closedBall (0 : X d) 1,
      ‖(f * g) (x+a) - (f * g) x‖ ≤ C * ‖a‖ := by
  let A := L '' Icc (0 : X d) (fun _ => (1 : ℝ))
  let B := Metric.closedBall (0 : X d) 1
  have hA : IsCompact A := isCompact_Icc.image L.continuous
  have hB : IsCompact B := isCompact_closedBall _ _
  have hdf := hg.continuous_fderiv one_ne_zero
  obtain ⟨S,hS⟩ := hA.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨T,hT⟩ := (hA.add hB).exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D,hD⟩ := (hA.add hB).exists_bound_of_continuousOn hdf.continuousOn
  refine ⟨K * T + S * D,?_⟩
  filter_upwards [ae_period_cell L] with x hx a ha
  have hd : ‖g (x+a) - g x‖ ≤ D * ‖a‖ := by
    let F := fun y => g (x+y)
    have hdif : Differentiable ℝ F :=
      (hg.differentiable one_ne_zero).comp (differentiable_id.const_add x)
    have hdb (y) (hy : y ∈ B) : ‖fderiv ℝ F y‖ ≤ D := by
      rw [show F = (fun y => g (x+y)) from rfl, fderiv_comp_add_left]
      exact hD _ (Set.add_mem_add hx hy)
    have hfold := (convex_closedBall (0 : X d) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hdif y) hdb (Metric.mem_closedBall_self zero_le_one) ha
    simpa [F] using hfold
  have hl := hf.norm_sub_le (x+a) x
  rw [add_sub_cancel_left] at hl
  simp only [Pi.mul_apply]
  rw [show f (x+a)*g (x+a)-f x*g x =
    (f (x+a)-f x) * g (x+a) + f x * (g (x+a)-g x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (K * ‖a‖) * T + S * (D * ‖a‖) :=
      add_le_add (mul_le_mul hl (hT _ (Set.add_mem_add hx ha)) (norm_nonneg _)
        (mul_nonneg K.2 (norm_nonneg _)))
        (mul_le_mul (hS x hx) hd (norm_nonneg _) ((norm_nonneg _).trans (hS x hx)))
    _ = _ := by ring

theorem weakGradient_lipschitz (c : Cell d) (hw : LipschitzWith K w)
    (hp : periodic c.lattice w) : weakGradient c w (jac w) := by
  have hm := jac_lipschitz_mem c hw
  refine ⟨hp,periodic_jac_univ hp,memLp_continuous c hw.continuous,hm,?_⟩
  intro φ hsφ hpφ i j
  let u := (Pi.single j (1:ℝ) : X d)
  let f : X d → ℝ := fun x => w x i
  have hF : LipschitzWith K f := by
    simpa only [one_mul] using! (LipschitzWith.eval (α := fun _ : Fin d => ℝ) i).comp hw
  have hd : ∀ᵐ x ∂c.avg, DifferentiableAt ℝ w x :=
    (average_ac c.lattice).ae_le hw.ae_differentiableAt
  have hs : ContDiff ℝ 1 φ := hsφ.of_le (by simp)
  have hcont : Continuous (f * φ) := hF.continuous.mul hs.continuous
  have hper : periodic c.lattice (f * φ) := by
    intro n x
    simp only [Pi.mul_apply,f,hp n x,hpφ n x]
  have hi : Integrable (fun x => jac w x i j * φ x) c.avg :=
    (memLp_entry hm i j).integrable_mul (memLp_continuous c hs.continuous)
  have hj : Integrable (fun x => w x i * fderiv ℝ φ x u) c.avg :=
    (memLp_continuous c hF.continuous).integrable_mul
      (memLp_continuous c ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hfd : ∀ᵐ x ∂c.avg, DifferentiableAt ℝ (f * φ) x :=
    hd.mono fun x hx => (differentiableAt_pi.mp hx i).mul ((hs.differentiable one_ne_zero) x)
  have hz := integral_fderiv_locally_lipschitz hcont hper hfd
    (local_product_bound hF hs c.lattice) u
  apply eq_neg_of_add_eq_zero_left
  change _ + (∫ x, w x i * fderiv ℝ φ x u ∂c.avg) = _
  rw [← integral_add hi hj,← hz]
  apply integral_congr_ae
  filter_upwards [hd] with x hx
  let ev : X d →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hfx : HasFDerivAt f (ev.comp (fderiv ℝ w x)) x :=
    ev.hasFDerivAt.comp x hx.hasFDerivAt
  rw [(hfx.mul ((hs.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
  change jac w x i j * φ x + w x i * fderiv ℝ φ x u =
    w x i * fderiv ℝ φ x u + φ x * jac w x i j
  ring

end Milton.P8
