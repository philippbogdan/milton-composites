import Milton.P8.PatchFacts
import Milton.Common.Periodic.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Periodic averaging on a cube for an arbitrary lattice. Compare the
integrand to its translate through r times a point of one period.
Integration on the overlap cancels by translation invariance of volume.
Only shrinking boundary remainders enter dominated convergence.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Filter Set
open scoped Topology

namespace Average

variable {d : ℕ} {L : Lattice d}

local instance probQ (d : ℕ) : IsProbabilityMeasure (volume.restrict (openCube d)) where
  measure_univ := by rw [Measure.restrict_apply_univ, volume_openCube]

local instance probL (L : Lattice d) : IsProbabilityMeasure (periodMeasure L) where
  measure_univ := by
    rw [periodMeasure_openCube, Measure.map_apply L.continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, volume_openCube]

abbrev PairSpace (d : ℕ) := X d × X d

abbrev space (L : Lattice d) :=
  (periodMeasure L).prod (volume.restrict (openCube d))

def crop (r : ℝ) (f : PairSpace d → ℝ) :=
  ((fun p : PairSpace d => p.2 + r • p.1) ⁻¹' openCube d).indicator f

theorem integrable_pair {f : PairSpace d → ℝ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ p, |f p| ≤ B) :
    Integrable f (space L) :=
  (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hb p))

theorem integrable_crop {f : PairSpace d → ℝ} (r : ℝ) (h : Integrable f (space L)) :
    Integrable (crop r f) (space L) :=
  h.indicator ((isOpen_openCube _).measurableSet.preimage (by fun_prop))

theorem ae_mem : ∀ᵐ p ∂space L, p.2 ∈ openCube d := by
  rw [ae_iff]
  refine measure_mono_null (t := (univ : Set (X d)) ×ˢ (openCube d)ᶜ)
    (fun _ hp => ⟨mem_univ _,hp⟩) ?_
  rw [space, Measure.prod_prod, Measure.restrict_apply (isOpen_openCube _).measurableSet.compl]
  simp

theorem crop_error {f : ℝ → PairSpace d → ℝ} {B : ℝ}
    (hm : ∀ r, Measurable (f r)) (hb : ∀ r p, |f r p| ≤ B)
    {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => (∫ p, f r p ∂space L) - ∫ p, crop (a r) (f r) p ∂space L)
      (𝓝[>] 0) (𝓝 0) := by
  have hi (r) : Integrable (f r) (space L) := integrable_pair (hm r) (hb r)
  let rem := fun r p => f r p - crop (a r) (f r) p
  have hr (r) : Integrable (rem r) (space L) :=
    (hi r).sub (integrable_crop _ (hi r))
  have hbound (r) (p : PairSpace d) : ‖rem r p‖ ≤ B := by
    unfold rem crop
    rw [Real.norm_eq_abs]
    by_cases h : p.2 + a r • p.1 ∈ openCube d
    · simp only [indicator_of_mem (show p ∈ (fun p : PairSpace d => p.2 + a r • p.1) ⁻¹'
        openCube d from h),sub_self,abs_zero]
      exact (abs_nonneg _).trans (hb r p)
    · rw [indicator_of_notMem (show p ∉ (fun p : PairSpace d => p.2 + a r • p.1) ⁻¹'
        openCube d from h),sub_zero]
      exact hb r p
  have hlim : ∀ᵐ p ∂space L, Tendsto (fun r => rem r p) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_mem] with p hp
    have ht : Tendsto (fun r => p.2 + a r • p.1) (𝓝[>] 0) (𝓝 (p.2 + (0:ℝ) • p.1)) :=
      tendsto_const_nhds.add (ha.smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually ((isOpen_openCube _).eventually_mem hp)] with r hr'
    simp only [rem,crop,indicator_of_mem
      (show p ∈ (fun p : PairSpace d => p.2 + a r • p.1) ⁻¹' openCube d from hr'),sub_self]
  have hc := tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun r => (hr r).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ (hbound r)) (integrable_const B) hlim
  simp only [integral_zero] at hc
  refine hc.congr' (Eventually.of_forall fun r => ?_)
  exact integral_sub (hi r) (integrable_crop _ (hi r))

theorem overlap (r : ℝ) (hr : 0 < r) (f : X d → ℝ) (y : X d) :
    (∫ x in openCube d, crop (-r) (fun p => f (r⁻¹ • p.2)) (y,x)) =
      ∫ x in openCube d, crop r (fun p => f (p.1 + r⁻¹ • p.2)) (y,x) := by
  rw [← integral_indicator (isOpen_openCube _).measurableSet,
      ← integral_indicator (isOpen_openCube _).measurableSet]
  let q := (openCube d).indicator
    (fun x => crop (-r) (fun p => f (r⁻¹ • p.2)) (y,x))
  change (∫ x, q x) = _
  rw [← integral_add_right_eq_self q (r • y)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hf : r⁻¹ • (x + r • y) = y + r⁻¹ • x := by
    rw [smul_add, inv_smul_smul₀ hr.ne', add_comm]
  by_cases hx : x ∈ openCube d <;> by_cases hy : x + r • y ∈ openCube d <;>
    simp [q,crop,indicator,hx,hy,hf]

end Average

open Average

theorem periodic_average {d : ℕ} {L : Lattice d} {f : X d → ℝ}
    (hm : Measurable f) (hp : periodic L f) (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun r : ℝ => ∫ x in openCube d, f (r⁻¹ • x)) (𝓝[>] 0)
      (𝓝 (∫ y, f y ∂periodMeasure L)) := by
  let _ := probQ d
  let _ := probL L
  obtain ⟨B,hB⟩ := hb
  let g := fun (r : ℝ) (p : PairSpace d) => f (r⁻¹ • p.2)
  let h := fun (r : ℝ) (p : PairSpace d) => f (p.1 + r⁻¹ • p.2)
  have mg (r) : Measurable (g r) := hm.comp (by fun_prop)
  have mh (r) : Measurable (h r) := hm.comp (by fun_prop)
  have bg (r) (p) : |g r p| ≤ B := hB _
  have bh (r) (p) : |h r p| ≤ B := hB _
  have ig (r) : Integrable (g r) (space L) := integrable_pair (mg r) (bg r)
  have ih (r) : Integrable (h r) (space L) := integrable_pair (mh r) (bh r)
  have eg (r) : (∫ p, g r p ∂space L) = ∫ x in openCube d, f (r⁻¹ • x) := by
    rw [integral_prod _ (ig r)]
    simp [g]
  have eh (r) : (∫ p, h r p ∂space L) = ∫ y, f y ∂periodMeasure L := by
    rw [integral_prod_symm _ (ih r)]
    simp [h,integral_add_periodic_univ hp]
  have em (r) (hr : 0 < r) :
      (∫ p, crop (-r) (g r) p ∂space L) = ∫ p, crop r (h r) p ∂space L := by
    rw [integral_prod _ (integrable_crop _ (ig r)), integral_prod _ (integrable_crop _ (ih r))]
    exact integral_congr_ae (ae_of_all _ (overlap r hr f))
  have hpos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by simpa using hpos.neg
  have hc := (crop_error (L := L) mg bg hneg).sub (crop_error (L := L) mh bh hpos)
  have ht := hc.add_const (∫ y, f y ∂periodMeasure L)
  rw [sub_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eg,eh,em r hr]
  ring

end Milton.P8
