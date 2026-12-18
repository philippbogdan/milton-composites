import Milton.Common.Circle
import Milton.Common.Mixable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
Integer-phase slabs have the same average on every fiber of a translated
test.  Varying the phase continuously selects a layout of exact fraction.
-/

noncomputable section
namespace Milton.Bounds

open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
attribute [local instance] circle_haar torus_haar

variable {d : ℕ} {k : Frequency d} {t : ℝ}

def arc (t : ℝ) : Set UnitAddCircle := Metric.closedBall 0 (t / 2)

theorem measurableSet_arc (t : ℝ) : MeasurableSet (arc t) :=
  measurableSet_closedBall

theorem arc_volume (ht : t ∈ Icc (0 : ℝ) 1) : volume.real (arc t) = t := by
  have h := AddCircle.volume_closedBall 1 (x := 0) (t / 2)
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  have hs : 2 * (t / 2) = t := by linarith
  rw [hs, min_eq_right ht.2] at h
  unfold Measure.real arc
  rw [show volume (Metric.closedBall (0 : UnitAddCircle) (t / 2)) = _ from h,
      ENNReal.toReal_ofReal ht.1]

theorem circle_sphere_measurable {r : ℝ} :
    MeasurableSet (Metric.sphere (0 : UnitAddCircle) r) :=
  (isClosed_eq (continuous_id'.dist continuous_const) continuous_const).measurableSet

theorem arc_boundary_null (ht : t ∈ Icc (0 : ℝ) 1) :
    volume (Metric.sphere (0 : UnitAddCircle) (t / 2)) = 0 := by
  let S := Metric.sphere (0 : UnitAddCircle) (t / 2)
  have hs : S ⊆ arc t := fun x hx => le_of_eq hx
  have hm : MeasurableSet S := circle_sphere_measurable
  have hv : volume.real S ≤ t :=
    (measureReal_mono hs).trans (arc_volume ht).le
  have hv0 : volume.real S ≤ 0 := by
    by_contra! hp
    let u := t - volume.real S / 2
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      constructor <;> unfold u <;> linarith [ht.2]
    have hut : u < t := by unfold u; linarith
    have hs' : Disjoint (arc u) S := by
      refine Set.disjoint_left.mpr fun x hx hxs => ?_
      change dist x 0 ≤ u / 2 at hx
      change dist x 0 = t / 2 at hxs
      linarith
    have sub : arc u ∪ S ⊆ arc t :=
      union_subset (Metric.closedBall_subset_closedBall (by linarith)) hs
    have hub := measureReal_mono (μ := volume) sub
    rw [measureReal_union hs' hm, arc_volume ht, arc_volume hu] at hub
    unfold u at hub
    linarith
  exact (measureReal_eq_zero_iff).mp (le_antisymm hv0 measureReal_nonneg)

def slab (k : Frequency d) (t : ℝ) (s : UnitAddCircle) : Set (T d) :=
  (fun x => dotCircle k x + s) ⁻¹' arc t

theorem measurableSet_slab (k : Frequency d) (t : ℝ) (s : UnitAddCircle) :
    MeasurableSet (slab k t s) :=
  (measurableSet_arc t).preimage ((continuous_dotCircle k).add continuous_const).measurable

theorem mp_slabPhase (hk : k ≠ 0) (s : UnitAddCircle) :
    MeasurePreserving (fun x => dotCircle k x + s) volume volume :=
  (measurePreserving_add_right volume s).comp (mp_dotCircle hk)

theorem slab_volume (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) (s : UnitAddCircle) :
    volume.real (slab k t s) = t :=
  ((mp_slabPhase hk s).measureReal_preimage (measurableSet_arc t).nullMeasurableSet).trans
    (arc_volume ht)

/-- Almost every point remains on the same side of a moving interface. -/
theorem slab_stable (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) (s : UnitAddCircle) :
    ∀ᵐ x : T d, ∀ᶠ u in 𝓝 s, (x ∈ slab k t u ↔ x ∈ slab k t s) := by
  have hn : ∀ᵐ x : T d, dist (dotCircle k x + s) 0 ≠ t / 2 := by
    rw [ae_iff]
    simp only [not_not]
    change volume ((fun x => dotCircle k x + s) ⁻¹'
      (Metric.sphere (0 : UnitAddCircle) (t / 2))) = 0
    rw [(mp_slabPhase hk s).measure_preimage circle_sphere_measurable.nullMeasurableSet,
      arc_boundary_null ht]
  filter_upwards [hn] with x hx
  have he : Tendsto (fun u => dist (dotCircle k x + u) 0) (𝓝 s)
      (𝓝 (dist (dotCircle k x + s) 0)) := by
    exact ((continuous_const.add continuous_id').dist continuous_const).tendsto s
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [he.eventually (gt_mem_nhds h)] with u hu
    exact iff_of_true (show dist (dotCircle k x + u) 0 ≤ _ from hu.le) h.le
  · filter_upwards [he.eventually (lt_mem_nhds h)] with u hu
    exact iff_of_false (show ¬dist (dotCircle k x + u) 0 ≤ _ from hu.not_ge) h.not_ge

def slabAverage (k : Frequency d) (t : ℝ) (g : T d → ℝ) (s : UnitAddCircle) : ℝ :=
  ∫ x, (slab k t s).indicator g x

variable {g : T d → ℝ}

theorem continuous_slabAverage (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g volume) : Continuous (slabAverage k t g) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply continuousAt_of_dominated (bound := fun x => ‖g x‖)
  · exact Eventually.of_forall fun u => (hg.indicator (measurableSet_slab k t u)).1
  · exact Eventually.of_forall fun u => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self _ _
  · exact hg.norm
  · filter_upwards [slab_stable hk ht s] with x hx
    apply (continuousAt_const (y := (slab k t s).indicator g x)).congr_of_eventuallyEq
    filter_upwards [hx] with u hu
    simp only [indicator_apply, hu]

theorem mean_slabAverage (k : Frequency d) (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g volume) : ∫ s, slabAverage k t g s = t * ∫ x, g x := by
  let S : Set (UnitAddCircle × T d) :=
    (fun p => dotCircle k p.2 + p.1) ⁻¹' arc t
  have hm : MeasurableSet S := (measurableSet_arc t).preimage
    (((continuous_dotCircle k).comp continuous_snd).add continuous_fst).measurable
  have hi : Integrable (Function.uncurry fun s x => (slab k t s).indicator g x)
      ((volume : Measure UnitAddCircle).prod volume) := by
    convert (hg.comp_snd (volume : Measure UnitAddCircle)).indicator hm using 1
    funext p
    simp [Function.uncurry, slab, S, indicator_apply]
  unfold slabAverage
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have heq : (fun s => (slab k t s).indicator g x) =
      fun s => (arc t).indicator (fun _ => g x) (dotCircle k x + s) := by
    funext s
    simp [slab, indicator_apply]
  change (∫ s, (slab k t s).indicator g x) = t * g x
  rw [heq, integral_add_left_eq_self, integral_indicator_const _ (measurableSet_arc t),
    arc_volume ht, smul_eq_mul]

theorem exists_shift (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : Integrable g volume) : ∃ s, slabAverage k t g s = t * ∫ x, g x := by
  have hc := continuous_slabAverage hk ht hg
  have hi : Integrable (slabAverage k t g) volume := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  apply intermediate_value_univ u v hc
  rw [← mean_slabAverage k ht hg]
  constructor
  · simpa using integral_mono (integrable_const _) hi
      (show (fun _ => slabAverage k t g u) ≤ slabAverage k t g from fun x => hu (mem_univ x))
  · simpa using integral_mono hi (integrable_const _)
      (show slabAverage k t g ≤ (fun _ => slabAverage k t g v) from fun x => hv (mem_univ x))

end Milton.Bounds
