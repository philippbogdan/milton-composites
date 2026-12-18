import Milton.Common.PeriodicPrimitive

/-! Differentiating smooth integrals against a compactly supported finite measure. -/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure A} [IsFiniteMeasure μ]
  {K : Set A} {F : X d × A → E}

private def leftDerivative (F : X d × A → E) (p : X d × A) : X d →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (X d) A)

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
private theorem leftDerivative_smooth (hs : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (leftDerivative F) :=
  (hs.fderiv_right (by simp)).clm_comp contDiff_const

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
private theorem leftDerivative_spec (hs : ContDiff ℝ ∞ F) (x : X d) (a : A) :
    HasFDerivAt (fun z => F (z,a)) (leftDerivative F (x,a)) x := by
  have h : HasFDerivAt (fun z => (z,a)) (ContinuousLinearMap.inl ℝ (X d) A) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
  exact ((hs.differentiable (by simp) (x,a)).hasFDerivAt).comp x h

omit [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [NormedSpace ℝ E] in
theorem continuous_compact_section (hs : Continuous F) (x : X d) :
    Continuous (fun a => F (x,a)) := hs.comp (continuous_const.prodMk continuous_id)

private theorem hasFDerivAt_compactIntegral (hk : IsCompact K) (hm : ∀ᵐ a ∂μ, a ∈ K)
    (hs : ContDiff ℝ ∞ F) (x : X d) :
    HasFDerivAt (fun z => ∫ a, F (z,a) ∂μ)
      (∫ a, leftDerivative F (x,a) ∂μ) x := by
  let B := Metric.closedBall x 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hd := (leftDerivative_smooth hs).continuous
  obtain ⟨C,hC⟩ := (hB.prod hk).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (F := fun z a => F (z,a)) (s := B)
    (F' := fun z a => leftDerivative F (z,a)) (bound := fun _ => C)
    (μ := μ) (x₀ := x)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun z =>
      (continuous_compact_section hs.continuous z).aestronglyMeasurable)
    (integrable_of_compact_carrier hk hm (continuous_compact_section hs.continuous x))
    (continuous_compact_section hd x).aestronglyMeasurable
    (hm.mono fun a ha z hz => hC (z,a) ⟨hz,ha⟩) (integrable_const _)
    (Eventually.of_forall fun a z _ => leftDerivative_spec hs z a)

theorem smooth_compactIntegral (hk : IsCompact K) (hm : ∀ᵐ a ∂μ, a ∈ K)
    (hs : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z => ∫ a, F (z,a) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (fun z => ∫ a, F (z,a) ∂μ) from
      fun x => (hasFDerivAt_compactIntegral hk hm hs x).differentiableAt).continuous
  | succ n ih =>
    have hd := hasFDerivAt_compactIntegral hk hm hs
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z => ∫ a, F (z,a) ∂μ) =
        (fun x => ∫ a, leftDerivative F (x,a) ∂μ) from funext fun x => (hd x).fderiv]
    exact ih (leftDerivative_smooth hs)

theorem partialX_compactIntegral {f : X d × A → ℝ}
    (hk : IsCompact K) (hm : ∀ᵐ a ∂μ, a ∈ K) (hs : ContDiff ℝ ∞ f)
    (i : Fin d) (x : X d) :
    partialX i (fun z => ∫ a, f (z,a) ∂μ) x =
      ∫ a, partialX i (fun z => f (z,a)) x ∂μ := by
  unfold partialX
  rw [(hasFDerivAt_compactIntegral hk hm hs x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_of_compact_carrier hk hm
      (continuous_compact_section (leftDerivative_smooth hs).continuous x))]
  exact integral_congr_ae (Eventually.of_forall fun a =>
    congrArg (fun L : X d →L[ℝ] ℝ => L (Pi.single i 1)) (leftDerivative_spec hs x a).fderiv.symm)

omit [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] in
theorem continuous_partialX_section {f : X d × A → ℝ} (hs : ContDiff ℝ ∞ f)
    (i : Fin d) (x : X d) :
    Continuous (fun a => partialX i (fun z => f (z,a)) x) := by
  unfold partialX
  simp_rw [fun a => (leftDerivative_spec hs x a).fderiv]
  exact (continuous_compact_section (leftDerivative_smooth hs).continuous x).clm_apply continuous_const

end Milton.Elastic
