import Milton.P9.Orbit

/-!
# Smooth extension from a shifted period

Near any point the lift equals one fixed translate of the original field,
including across the boundary of the shifted period. This gives the
derivative identity without differentiating a fractional-part function.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ} {L : Lattice d} {a x : X d} {S : Set (X d)}

theorem shifted_zero (L : Lattice d) : shifted L 0 = openPeriod L := by
  ext y
  simp [shifted]

theorem shifted_open (L : Lattice d) (a : X d) : IsOpen (shifted L a) :=
  (isOpen_openPeriod L).preimage (continuous_id.sub continuous_const)

theorem compact_of_shifted (hs : S ⊆ shifted L a) (hc : IsClosed S) : IsCompact S := by
  have ha : Continuous (fun x : X d => a + x) := continuous_const.add continuous_id
  apply ((periodBox_compact L).image ha).of_isClosed_subset hc
  intro x hx
  exact ⟨x - a,image_mono (openCube_subset d) (hs hx),add_sub_cancel _ _⟩

theorem shifted_rep_self (hx : x ∈ shifted L a) : a + wrap L (x-a) = x := by
  rw [wrap_eq_self (show x-a ∈ openPeriod L from hx),add_sub_cancel]

theorem shifted_rep_periodic (L : Lattice d) (a : X d) :
    periodic L (fun x => a + wrap L (x-a)) := by
  intro n x
  simp only [← sub_add_eq_add_sub,wrap_add]

section
variable {E : Type} {f : X d → E}

theorem lift_eq (f : X d → E) (hx : x ∈ shifted L a) : lift L a f x = f x :=
  congrArg f (shifted_rep_self hx)

theorem lift_periodic (L : Lattice d) (a : X d) (f : X d → E) :
    periodic L (lift L a f) := fun n x => congrArg f (shifted_rep_periodic L a n x)

theorem lift_self (hp : periodic L f) (a x : X d) : lift L a f x = f x := by
  obtain ⟨n,hn⟩ := shifted_rep L a x
  rw [lift,← hn,hp n x]

variable [Zero E]

theorem lift_zero_of_notMem (hs : Function.support f ⊆ S)
    (hx : x ∉ orbit L S) : lift L a f x = 0 := by
  obtain ⟨n,hn⟩ := shifted_rep L a x
  by_contra h
  exact hx ⟨n,by rw [hn]; exact hs h⟩

theorem lift_support (hs : tsupport f ⊆ shifted L a) :
    tsupport (lift L a f) ⊆ orbit L (tsupport f) := by
  apply closure_minimal _ (orbit_closed hs (compact_of_shifted hs (isClosed_tsupport _)))
  intro x hx
  exact by_contra fun h => hx (lift_zero_of_notMem (subset_tsupport f) h)

theorem lift_local (hs : tsupport f ⊆ shifted L a) (x : X d) :
    ∃ b : X d, x + b = a + wrap L (x-a) ∧
      lift L a f =ᶠ[𝓝 x] (fun y => f (y+b)) := by
  obtain ⟨n,hn⟩ := shifted_rep L a x
  let b := L (fun i => (n i : ℝ))
  refine ⟨b,hn,?_⟩
  by_cases ha : x + b ∈ shifted L a
  · have hc : Continuous (fun y : X d => y + b) := continuous_id.add continuous_const
    filter_upwards [(hc.tendsto x).eventually ((shifted_open L a).mem_nhds ha)] with y hy
    exact congrArg f (shifted_rep_eq (n := n) hy)
  · have hx : x ∉ orbit L (tsupport f) := by
      intro h
      exact ha (by rw [show x+b = _ from hn]; exact hs ((orbit_iff hs).mp h))
    have hc := orbit_closed hs (compact_of_shifted hs (isClosed_tsupport _))
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    have hz : f (y+b) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy ⟨n,h⟩)
    exact (lift_zero_of_notMem (subset_tsupport f) hy).trans hz.symm

theorem lift_identical {b : X d} (ha : Function.support f ⊆ shifted L a)
    (hb : Function.support f ⊆ shifted L b) : lift L a f = lift L b f := by
  funext x
  by_cases h : x ∈ orbit L (Function.support f)
  · obtain ⟨n,hn⟩ := h
    rw [← lift_periodic L a f n x,← lift_periodic L b f n x,lift_eq f (ha hn),lift_eq f (hb hn)]
  · exact (lift_zero_of_notMem Subset.rfl h).trans (lift_zero_of_notMem Subset.rfl h).symm

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}

theorem lift_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ shifted L a) :
    ContDiff ℝ ∞ (lift L a f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨b,_,he⟩ := lift_local hs x
  have h : ContDiff ℝ ∞ (fun y => f (y+b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  exact h.contDiffAt.congr_of_eventuallyEq he

theorem lift_fderiv (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ shifted L a) (x v : X d) :
    fderiv ℝ (lift L a f) x v = fderiv ℝ f (a + wrap L (x-a)) v := by
  obtain ⟨b,hb,he⟩ := lift_local hs x
  have h := ((hf.differentiable (by simp) (x+b)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const b))
  rw [(h.congr_of_eventuallyEq he).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,hb]

theorem lift_integral (hs : Function.support f ⊆ shifted L a) :
    (∫ x, lift L a f x ∂periodMeasure L) =
      (volume.real (openPeriod L))⁻¹ • (∫ x, f x) := by
  rw [← integral_add_periodic_univ (lift_periodic L a f) a,periodMeasure_eq_restrict,
    integral_smul_measure, ENNReal.toReal_inv, ← integral_add_right_eq_self f a]
  have he : (∫ x in openPeriod L, f (x+a)) = ∫ x, f (x+a) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra h
    have hh : y + a - a ∈ openPeriod L := hs h
    exact hy (by rwa [add_sub_cancel_right] at hh)
  rw [← he]
  congr 1
  apply setIntegral_congr_fun (isOpen_openPeriod L).measurableSet
  intro x hx
  exact lift_eq _ (show x + a - a ∈ openPeriod L by rwa [add_sub_cancel_right])

theorem orbit_integral (hs : S ⊆ shifted L a) (hc : IsCompact S) (hp : periodic L f) :
    (∫ x in orbit L S, f x ∂periodMeasure L) =
      (volume.real (openPeriod L))⁻¹ • (∫ x in S, f x) := by
  have he : (orbit L S).indicator f = lift L a (S.indicator f) := by
    funext x
    by_cases h : x ∈ orbit L S
    · rw [indicator_of_mem h,lift,indicator_of_mem ((orbit_iff hs).mp h)]
      exact (lift_self hp a x).symm
    · rw [indicator_of_notMem h,lift,indicator_of_notMem (mt (orbit_iff hs).mpr h)]
  rw [← integral_indicator (orbit_closed hs hc).measurableSet,he,← integral_indicator hc.measurableSet]
  apply lift_integral
  intro x hx
  apply hs
  exact by_contra fun h => hx (indicator_of_notMem h _)

end

theorem lift_div {σ : Field d} (hf : ContDiff ℝ ∞ σ) (hs : tsupport σ ⊆ shifted L a)
    (x : X d) : divStress (lift L a σ) x = divStress σ (a + wrap L (x-a)) := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  have h : tsupport (fun y => (σ y).val (i,j)) ⊆ shifted L a :=
    (tsupport_comp_subset (g := coeff i j) (map_zero _) σ).trans hs
  exact lift_fderiv (contDiff_coeff hf i j) h x _

end Milton.P9
