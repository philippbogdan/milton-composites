import Milton.P9.RigidEnds

/-!
# A single solid for fixed joints

The solid consists of the original closed pieces and all translates of
the inserted compact joint sets. Its boundary measure is controlled by
a finite sum even when individual joint sets have infinitely many pieces.
The displacement cost on the union is bounded by the sum of the local costs.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ} {ι : Type} [Fintype ι] {a : X d} {R : Submodule ℝ (V d)}
  {p : ℝ → ℝ} {B δ : ℝ} {c : Cell d} {K : Set (X d)} {q : ι → Bar d}
  {J : ι → Set (X d)} {E : V d} {w : X d → X d} {u : ι → X d → X d}

def augmented (c : Cell d) (q : ι → Bar d) (J : ι → Set (X d)) : Set (X d) :=
  c.solid ∪ ⋃ j, orbit c.lattice ((q j).point '' J j)

omit [Fintype ι] in
theorem augmented_periodic (c : Cell d) (q : ι → Bar d) (J : ι → Set (X d)) :
    periodic c.lattice (fun x => x ∈ augmented c q J) := by
  intro n x
  simp only [augmented,mem_union,mem_iUnion,c.repeats n x,orbit_per _ _ n x]

omit [Fintype ι] in
theorem augmented_subset (c : Cell d) (q : ι → Bar d) (J : ι → Set (X d)) :
    c.solid ⊆ augmented c q J := subset_union_left

theorem trialStrain_eventuallyEq {w v : X d → X d} {x : X d} (h : w =ᶠ[𝓝 x] v) (E : V d) :
    trialStrain E w x = trialStrain E v x := by
  unfold trialStrain jac
  rw [h.fderiv_eq]

theorem augmented_integral_le {f : X d → ℝ} (hm : MeasurableSet (augmented c q J))
    (ho : ∀ j, MeasurableSet (orbit c.lattice ((q j).point '' J j)))
    (hi : Integrable f c.avg) (hn : ∀ x, 0 ≤ f x) (hz : ∀ x ∈ c.solid, f x = 0) :
    (∫ x in augmented c q J, f x ∂c.avg) ≤
      ∑ j, ∫ x in orbit c.lattice ((q j).point '' J j), f x ∂c.avg := by
  let U := fun j => orbit c.lattice ((q j).point '' J j)
  have hint (j) (_ : j ∈ Finset.univ) : Integrable ((U j).indicator f) c.avg :=
    hi.indicator (ho j)
  rw [← integral_indicator hm]
  simp_rw [← integral_indicator (ho _)]
  rw [← integral_finsetSum _ hint]
  apply integral_mono (hi.indicator hm) (integrable_finsetSum _ hint)
  intro x
  have hpos (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ (U j).indicator f x :=
    indicator_nonneg (fun _ _ => hn _) _
  by_cases hx : x ∈ augmented c q J
  · rw [indicator_of_mem hx]
    rcases hx with h|h
    · rw [hz x h]
      exact Finset.sum_nonneg hpos
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact (indicator_of_mem (show x ∈ U j from hj) f).symm.le.trans
        (Finset.single_le_sum hpos (Finset.mem_univ j))
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hpos

namespace BarFrame
variable (h : BarFrame R p B δ c K a q)
include h

theorem image_shift (hj : ∀ j, JointSet (q j).i (J j)) (j : ι) :
    (q j).point '' J j ⊆ shifted c.lattice a :=
  (image_mono (hj j).inside).trans (h.stay j)

theorem image_closed (hj : ∀ j, JointSet (q j).i (J j)) (j : ι) :
    IsClosed (orbit c.lattice ((q j).point '' J j)) :=
  orbit_closed (h.image_shift hj j) ((hj j).compact.image (q j).smooth_point.continuous)

theorem augmented_closed (hd : dimOK d) (hj : ∀ j, JointSet (q j).i (J j)) :
    IsClosed (augmented c q J) :=
  (h.finite hd).1.union (isClosed_iUnion_of_finite (h.image_closed hj))

theorem augmented_cell (hd : dimOK d) (hj : ∀ j, JointSet (q j).i (J j))
    (hf : ∀ j, Measure.hausdorffMeasure ((d:ℝ)-1) (frontier (J j)) < ⊤) :
    ∃ c' : Cell d, c'.lattice = c.lattice ∧ c'.solid = augmented c q J ∧ finiteInterface c' := by
  have hc := h.augmented_closed hd hj
  let c' : Cell d := ⟨c.lattice,augmented c q J,hc.measurableSet.nullMeasurableSet,
    augmented_periodic c q J⟩
  refine ⟨c',rfl,rfl,hc,?_⟩
  let S := fun j => orbit c.lattice ((q j).point '' J j)
  let T := fun j => frontier (S j) ∩ periodBox c.lattice
  have ht (j) : Measure.hausdorffMeasure ((d:ℝ)-1) (T j) < ⊤ := by
    apply orbit_finite hd (h.image_shift hj j) ((hj j).compact.image (q j).smooth_point.continuous)
    change Measure.hausdorffMeasure ((d:ℝ)-1) (frontier ((q j).homeo '' J j)) < ⊤
    rw [← (q j).homeo.image_frontier]
    exact finite_image (q j).point_lipschitz (by rcases hd with rfl|rfl <;> norm_num) (hf j)
  apply lt_of_le_of_lt _ (measure_union_lt_top (h.finite hd).2 (P8.finite_iUnion T ht))
  apply measure_mono
  rintro x ⟨hx,hb⟩
  rcases hc.frontier_subset hx with hu|hu
  · exact Or.inl ⟨⟨subset_closure hu,
      fun hi => hx.2 (interior_mono (augmented_subset c q J) hi)⟩,hb⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    have he : S j ⊆ augmented c q J := fun _ h => Or.inr (mem_iUnion.mpr ⟨j,h⟩)
    exact Or.inr (mem_iUnion.mpr ⟨j,⟨subset_closure hj,fun hi =>
      hx.2 (interior_mono he hi)⟩,hb⟩)

theorem motion_cost (hc : IsClosed c.solid) (hj : ∀ j, JointSet (q j).i (J j))
    (hw : ContDiff ℝ ∞ w) (hp : periodic c.lattice w)
    (hz : ∀ x ∈ c.solid, trialStrain E w x = 0)
    (hu : ∀ j, OnBar (q j) (u j)) {b : ℝ}
    (hb : ∀ j, (∫ x in (q j).point '' J j,
      ‖trialStrain E (fun y => w y + u j y) x‖^2) ≤ b) :
    (∫ x in augmented c q J, ‖trialStrain E (patched c.lattice a w u) x‖^2 ∂c.avg) ≤
      (Fintype.card ι : ℝ) * ((volume.real (openPeriod c.lattice))⁻¹ * b) := by
  let W := patched c.lattice a w u
  let f := fun x => ‖trialStrain E W x‖^2
  have hs : ContDiff ℝ ∞ W := h.patched_smooth hw hu
  have hi : Integrable f c.avg :=
    integrable_period_continuous _ ((trialStrain_continuous (e := E) hs).norm.pow 2)
  have hzero (x) (hx : x ∈ c.solid) : f x = 0 := by
    have he : trialStrain E W x = trialStrain E w x :=
      trialStrain_eventuallyEq (h.patched_solid w hu hx) E
    simp only [f,he,hz x hx,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  have hper : periodic c.lattice f := by
    intro n x
    exact congrArg (fun v : V d => ‖v‖^2)
      (trialStrain_periodic (e := E) hs (patched_periodic hp _ _) n x)
  have hclosed : IsClosed (augmented c q J) :=
    hc.union (isClosed_iUnion_of_finite (h.image_closed hj))
  refine (augmented_integral_le hclosed.measurableSet
    (fun j => (h.image_closed hj j).measurableSet) hi (fun _ => sq_nonneg _) hzero).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have hk := (hj j).compact.image (q j).smooth_point.continuous
  unfold Cell.avg
  rw [orbit_integral (h.image_shift hj j) hk hper]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  refine le_trans ?_ (hb j)
  apply le_of_eq
  apply setIntegral_congr_fun hk.measurableSet
  rintro _ ⟨z,hz,rfl⟩
  have hx : (q j).point z ∈ (q j).region := ⟨z,(hj j).inside hz,rfl⟩
  exact congrArg (fun v : V d => ‖v‖^2)
    (trialStrain_eventuallyEq (h.patched_local w hu hx) E)

end BarFrame
end Milton.P9
