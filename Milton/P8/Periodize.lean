import Milton.Common.SmoothElastic
import Milton.P8.PatchMeasure
import Mathlib.Tactic.Linarith

/-!
A smooth correction supported inside one open cube gives a genuine
periodic field on any lattice containing the cube. The fractional-part
map itself need not be continuous on a face of the period. The first
lemmas justify the chain rule across those faces.
-/

noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set Topology
open scoped ContDiff InnerProductSpace

variable {d : ℕ} {L : Lattice d} {E : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wrap_translate (L : Lattice d) (x : X d) :
    ∃ n : Fin d → ℤ, x + L (fun i => ↑(n i)) = wrap L x := by
  refine ⟨fun i => -⌊L.symm x i⌋, ?_⟩
  apply L.symm.injective
  rw [map_add, L.symm_apply_apply, wrap, L.symm_apply_apply]
  funext i
  simp [Int.fract, sub_eq_add_neg]

theorem wrap_boundary_index {x : X d} (hx : wrap L x ∉ openPeriod L) :
    ∃ i, L.symm x i = (⌊L.symm x i⌋ : ℝ) := by
  by_contra! h
  apply hx
  rw [mem_openPeriod, wrap, L.symm_apply_apply, mem_openCube]
  intro i
  refine ⟨(Int.fract_nonneg _).lt_of_ne ?_, Int.fract_lt_one _⟩
  exact Ne.symm (sub_ne_zero.mpr (h i))

theorem Patch.eventually_off (q : Patch L) {x : X d}
    (hx : wrap L x ∉ openPeriod L) :
    ∀ᶠ y in 𝓝 x, wrap L y ∉ q.region := by
  obtain ⟨i, hi⟩ := wrap_boundary_index hx
  let f : X d → ℝ := fun z => L.symm z i
  have hf : Continuous f := (continuous_apply i).comp L.symm.continuous
  let K := q.place '' closedCube d
  have hc : IsCompact K := (isCompact_closedCube d).image q.continuous_place
  have hn : K.Nonempty := by
    refine ⟨q.place 0, 0, ?_, rfl⟩
    exact ⟨le_rfl, fun _ => zero_le_one⟩
  have hsub : K ⊆ openPeriod L := by
    rintro _ ⟨u,hu,rfl⟩
    exact q.inside u hu
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hlo : 0 < f a := (mem_openCube.mp (mem_openPeriod.mp (hsub ha)) i).1
  have hhi : f b < 1 := (mem_openCube.mp (mem_openPeriod.mp (hsub hb)) i).2
  have hδ : 0 < min (f a) (1 - f b) := lt_min hlo (sub_pos.mpr hhi)
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto x) _ hδ] with y hxy
  rw [Real.dist_eq, abs_lt, lt_min_iff] at hxy
  intro hy
  have hyK : wrap L y ∈ K := image_mono (openCube_subset d) hy
  have hl : f a ≤ f (wrap L y) := hmin hyK
  have hu : f (wrap L y) ≤ f b := hmax hyK
  have hfy : f (wrap L y) = f y - (⌊f y⌋ : ℝ) := by
    simp only [f, wrap, L.symm_apply_apply]
    rfl
  rw [hfy] at hl hu
  change f x = (⌊f x⌋ : ℝ) at hi
  rcases le_or_gt ⌊f x⌋ ⌊f y⌋ with h | h
  · have h' : (⌊f x⌋ : ℝ) ≤ ⌊f y⌋ := by exact_mod_cast h
    linarith only [hl, h', hi, hxy.2.1]
  · have h' : (⌊f y⌋ : ℝ) + 1 ≤ ⌊f x⌋ := by
      exact_mod_cast Int.add_one_le_iff.mpr h
    have hs : -(1 - f b) ≤ -min (f a) (1 - f b) := neg_le_neg (min_le_right _ _)
    linarith only [hu, h', hi, hs, hxy.1]

namespace Patch

variable (q : Patch L) {g : X d → E}

/-- Pull back a local correction, taking the zero exterior automatically
from the support condition used in the following lemmas. -/
def liftField (g : X d → E) (x : X d) : E :=
  g (q.coord (wrap L x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_liftField (g : X d → E) : periodic L (q.liftField g) := by
  intro n x
  simp only [liftField, wrap_add]

omit [NormedSpace ℝ E] in
theorem correction_zero (hg : tsupport g ⊆ openCube d) {x : X d} (hx : x ∉ q.region) :
    g (q.coord x) = 0 := by
  by_contra h
  exact hx (q.mem_region.mpr (hg ((subset_tsupport g) h)))

omit [NormedSpace ℝ E] in
/-- Locally one fixed integer translate suffices, even on a period face. -/
theorem liftField_local (hg : tsupport g ⊆ openCube d) (x : X d) :
    ∃ a : X d, x + a = wrap L x ∧
      q.liftField g =ᶠ[𝓝 x] (fun y => g (q.coord (y + a))) := by
  obtain ⟨n,hn⟩ := wrap_translate L x
  let a := L (fun i => ↑(n i))
  refine ⟨a,hn,?_⟩
  have hcont : Continuous (fun y => y + a) := continuous_id.add continuous_const
  by_cases hx : wrap L x ∈ openPeriod L
  · have hi : x + a ∈ openPeriod L := hn.symm ▸ hx
    filter_upwards [(hcont.tendsto x).eventually ((isOpen_openPeriod L).mem_nhds hi)] with y hy
    change y + a ∈ openPeriod L at hy
    have heq : wrap L y = y + a := (wrap_add L n y).symm.trans (wrap_eq_self hy)
    exact congrArg (fun u => g (q.coord u)) heq
  · have hc := (isCompact_closedCube d).image q.continuous_place
    have hi : x + a ∈ (q.place '' closedCube d)ᶜ := by
      rintro ⟨z,hz,h⟩
      apply hx
      rw [← hn]
      exact h ▸ q.inside z hz
    filter_upwards [q.eventually_off hx,
      (hcont.tendsto x).eventually (hc.isClosed.isOpen_compl.mem_nhds hi)] with y hy hy'
    have hne : y + a ∉ q.region := fun h => hy' (image_mono (openCube_subset d) h)
    exact (q.correction_zero hg hy).trans (q.correction_zero hg hne).symm

theorem contDiff_liftField (hg : tsupport g ⊆ openCube d)
    (hs : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (q.liftField g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨a, _, heq⟩ := q.liftField_local hg x
  have h : ContDiff ℝ ∞ (fun y => g (q.coord (y + a))) :=
    hs.comp (q.contDiff_coord.comp (contDiff_id.add contDiff_const))
  exact h.contDiffAt.congr_of_eventuallyEq heq

theorem fderiv_liftField (hg : tsupport g ⊆ openCube d) (hs : ContDiff ℝ ∞ g)
    (x v : X d) :
    fderiv ℝ (q.liftField g) x v =
      q.side⁻¹ • fderiv ℝ g (q.coord (wrap L x)) v := by
  obtain ⟨a,ha,heq⟩ := q.liftField_local hg x
  have ht : HasFDerivAt (fun y => q.coord (y + a))
      (q.side⁻¹ • ContinuousLinearMap.id ℝ (X d)) x :=
    (((hasFDerivAt_id x).add_const a).sub_const q.base).fun_const_smul _
  have h := ((hs.differentiable (by simp) (q.coord (x+a))).hasFDerivAt.comp x ht)
  rw [(h.congr_of_eventuallyEq heq).fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul, ha]

theorem integral_liftField [CompleteSpace E] (hg : tsupport g ⊆ openCube d)
    (hs : Continuous g) :
    (∫ x, q.liftField g x ∂periodMeasure L) = q.share • (∫ x in openCube d, g x) := by
  rw [← integral_patch q hs, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => q.correction_zero hg hx)]
  apply integral_congr_ae
  filter_upwards [ae_mem_openPeriod L] with x hx
  simp only [liftField, wrap_eq_self hx]

theorem jac_scaled {w : X d → X d} (hg : tsupport w ⊆ openCube d)
    (hs : ContDiff ℝ ∞ w) (x : X d) :
    jac (fun y => q.side • q.liftField w y) x = jac w (q.coord (wrap L x)) := by
  have h := (q.contDiff_liftField hg hs).differentiable (by simp) x
  have hder := (h.hasFDerivAt.fun_const_smul q.side).fderiv
  funext i j
  unfold jac
  rw [hder, smul_apply, q.fderiv_liftField hg hs, smul_inv_smul₀ q.side_pos.ne']

theorem liftField_div_free {τ : Field d} (hg : tsupport τ ⊆ openCube d)
    (hs : ContDiff ℝ ∞ τ)
    (hd : ∀ x i, ∑ j, fderiv ℝ (fun x => (τ x).val (i,j)) x (Pi.single j 1) = 0)
    (x : X d) (i : Fin d) :
    ∑ j, fderiv ℝ (fun x => (q.liftField τ x).val (i,j)) x (Pi.single j 1) = 0 := by
  have hz := congrArg (fun r : ℝ => q.side⁻¹ * r) (hd (q.coord (wrap L x)) i)
  dsimp only at hz
  rw [mul_zero, Finset.mul_sum] at hz
  rw [← hz]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : tsupport (fun y => (τ y).val (i,j)) ⊆ openCube d :=
    (tsupport_comp_subset (g := coeff i j) (map_zero _) τ).trans hg
  exact q.fderiv_liftField hsub (contDiff_coeff hs i j) x (Pi.single j 1)

end Patch

theorem correction_mean_zero {F : V d} {z τ : Field d}
    (hz : (∫ x in openCube d, z x) = F) (hs : Continuous τ)
    (heq : ∀ x, z x = F + τ x) :
    (∫ x in openCube d, τ x) = 0 := by
  have ht : IntegrableOn τ (openCube d) :=
    (hs.continuousOn.integrableOn_compact (isCompact_closedCube d)).mono_set (openCube_subset d)
  have hf : IntegrableOn (fun _ : X d => F) (openCube d) :=
    integrableOn_const (by simp [volume_openCube])
  rw [funext heq, integral_add hf ht, setIntegral_const, Measure.real,
    volume_openCube, ENNReal.toReal_one, one_smul] at hz
  exact add_left_cancel (hz.trans (add_zero F).symm)

theorem jac_zero_off {w : X d → X d} (hg : tsupport w ⊆ openCube d)
    {x : X d} (hx : x ∉ openCube d) : sym (jac w x) = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport w from fun h => hx (hg h))
  have hw : fderiv ℝ w x = 0 := by rw [h.fderiv_eq, fderiv_zero]; rfl
  have hj : jac w x = 0 := by
    funext i j
    rw [jac, hw]
    rfl
  rw [hj]
  exact (symMap d).map_zero

/-- Insert one smooth, compactly supported correction in physical coordinates.
Neither the exterior cell nor its lattice is changed. -/
theorem primal_patch {c : Cell d} {p : Phase} (q : Patch c.lattice) {z : Field d}
    {F : V d} (ht : localTest p F z) :
    ∃ z', primal c p 0 z' ∧ ∀ x ∈ openPeriod c.lattice,
      (x ∈ q.region → z' x = z (q.coord x) - F) ∧
      (x ∉ q.region → z' x = 0) := by
  cases p with
  | void =>
    obtain ⟨_,w,hs,hg,heq⟩ := ht
    let u := fun y => q.side • q.liftField w y
    have hu : ContDiff ℝ 1 u := ((q.contDiff_liftField hg hs).const_smul _).of_le (by simp)
    have hp : periodic c.lattice u := by
      intro n x
      simp only [u, q.periodic_liftField w n x]
    refine ⟨_,strain_smooth c 0 hu hp,?_⟩
    intro x hx
    have hj : jac u x = jac w (q.coord x) := by
      rw [show jac u x = _ from q.jac_scaled hg hs x, wrap_eq_self hx]
    rw [zero_add, hj, heq]
    constructor
    · intro _
      change sym (jac w (q.coord x)) = F + sym (jac w (q.coord x)) - F
      rw [add_sub_cancel_left]
    · intro hn
      exact jac_zero_off hg (fun h => hn (q.mem_region.mpr h))
  | rigid =>
    obtain ⟨hz,τ,hs,hg,hd,heq⟩ := ht
    have hm : (∫ x, q.liftField τ x ∂c.avg) = 0 := by
      change (∫ x, q.liftField τ x ∂periodMeasure c.lattice) = 0
      rw [q.integral_liftField hg hs.continuous,
        correction_mean_zero hz hs.continuous heq, smul_zero]
    refine ⟨q.liftField τ,stress_smooth c 0 (q.contDiff_liftField hg hs)
      (q.periodic_liftField τ) hm (q.liftField_div_free hg hs hd),?_⟩
    intro x hx
    rw [Patch.liftField, wrap_eq_self hx, heq, add_sub_cancel_left]
    exact ⟨fun _ => rfl, q.correction_zero hg⟩

end Milton.P8
