import Milton.P8.PatchFacts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
The period has normalized mass one even when the chosen physical basis
has nonunit determinant. Every test inserted into a patch is weighted by
the physical volume of the patch divided by that of the period.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set
open scoped ENNReal Pointwise

variable {d : ℕ} {L : Lattice d}

theorem volume_openPeriod_pos (L : Lattice d) : 0 < volume (openPeriod L) := by
  refine (isOpen_openPeriod L).measure_pos volume ?_
  refine ⟨L (fun _ => 1/2), fun _ => 1/2, mem_openCube.mpr ?_, rfl⟩
  intro i
  norm_num

theorem volume_openPeriod_ne_top (L : Lattice d) : volume (openPeriod L) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (image_mono (openCube_subset d)))
    ((isCompact_closedCube d).image L.continuous).measure_lt_top).ne

theorem measureReal_openPeriod_pos (L : Lattice d) : 0 < volume.real (openPeriod L) :=
  ENNReal.toReal_pos (volume_openPeriod_pos L).ne' (volume_openPeriod_ne_top L)

theorem volume_openPeriod_image (L : Lattice d) (s : Set (X d)) :
    volume (L '' s) = volume (openPeriod L) * volume s := by
  rw [openPeriod, Measure.addHaar_image_continuousLinearEquiv,
    Measure.addHaar_image_continuousLinearEquiv, volume_openCube, mul_one]

theorem periodMeasure_apply (L : Lattice d) (s : Set (X d)) :
    periodMeasure L s = volume (s ∩ openPeriod L) / volume (openPeriod L) := by
  have h : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [periodMeasure_openCube, h.map_apply,
    Measure.restrict_apply' (isOpen_openCube d).measurableSet]
  have hs : L '' (L ⁻¹' s ∩ openCube d) = s ∩ openPeriod L := by
    rw [image_inter L.injective, image_preimage_eq _ L.surjective]
    rfl
  rw [← hs, volume_openPeriod_image, div_eq_mul_inv, mul_comm (volume (openPeriod L)),
    mul_assoc, ENNReal.mul_inv_cancel (volume_openPeriod_pos L).ne' (volume_openPeriod_ne_top L),
    mul_one]

theorem periodMeasure_apply_of_subset {s : Set (X d)} (hs : s ⊆ openPeriod L) :
    periodMeasure L s = volume s / volume (openPeriod L) := by
  rw [periodMeasure_apply, inter_eq_self_of_subset_left hs]

theorem periodMeasure_eq_restrict (L : Lattice d) :
    periodMeasure L = (volume (openPeriod L))⁻¹ • volume.restrict (openPeriod L) := by
  ext s hs
  rw [periodMeasure_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    div_eq_mul_inv, mul_comm]

theorem periodMeasureReal_apply_of_subset {s : Set (X d)} (hs : s ⊆ openPeriod L) :
    (periodMeasure L).real s = volume.real s / volume.real (openPeriod L) := by
  rw [measureReal_def, periodMeasure_apply_of_subset hs, ENNReal.toReal_div]
  rfl

namespace Patch

variable (q : Patch L)

def homeo : X d ≃ₜ X d where
  toFun := q.place
  invFun := q.coord
  left_inv := q.coord_place
  right_inv := q.place_coord
  continuous_toFun := q.continuous_place
  continuous_invFun := q.continuous_coord

theorem measurableEmbedding_place : MeasurableEmbedding q.place :=
  q.homeo.measurableEmbedding

theorem measurableEmbedding_coord : MeasurableEmbedding q.coord :=
  q.homeo.symm.measurableEmbedding

theorem volume_place (s : Set (X d)) :
    volume (q.place '' s) = ENNReal.ofReal (q.side ^ d) * volume s := by
  have h : q.place '' s = (fun x => q.base + x) '' (q.side • s) := by
    change _ = (fun x => q.base + x) '' ((fun x => q.side • x) '' s)
    rw [image_image]
    rfl
  have ht : MeasurableEmbedding (fun x => q.base + x) :=
    (Homeomorph.addLeft q.base).measurableEmbedding
  rw [h]
  conv_lhs => rw [← map_add_left_eq_self volume q.base, ht.map_apply,
    preimage_image_eq _ ht.injective]
  rw [Measure.addHaar_smul_of_nonneg _ q.side_pos.le]
  simp [X]

theorem volume_region : volume q.region = ENNReal.ofReal (q.side ^ d) := by
  rw [region, volume_place, volume_openCube, mul_one]

theorem share_eq : q.share = q.side ^ d / volume.real (openPeriod L) := by
  rw [share, periodMeasureReal_apply_of_subset q.region_subset, measureReal_def,
    volume_region, ENNReal.toReal_ofReal (pow_nonneg q.side_pos.le d)]

theorem share_pos : 0 < q.share := by
  rw [share_eq]
  exact div_pos (pow_pos q.side_pos _) (measureReal_openPeriod_pos L)

/-- This identity of measures covers arbitrary integrands and also
allows null sets to be transported. -/
theorem restrict_eq :
    (periodMeasure L).restrict q.region =
      (periodMeasure L q.region) • Measure.map q.place (volume.restrict (openCube d)) := by
  ext s hs
  have hinter : q.place '' (q.place ⁻¹' s ∩ openCube d) = s ∩ q.region := by
    rw [image_inter q.measurableEmbedding_place.injective,
      image_preimage_eq _ (show Function.Surjective q.place from q.homeo.surjective)]
    rfl
  rw [Measure.restrict_apply hs,
    periodMeasure_apply_of_subset (inter_subset_right.trans q.region_subset),
    smul_apply, smul_eq_mul, periodMeasure_apply_of_subset q.region_subset,
    q.measurableEmbedding_place.map_apply, Measure.restrict_apply' (isOpen_openCube d).measurableSet,
    ← hinter, volume_place, volume_region, div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

end Patch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_patch_comp (q : Patch L) (τ : X d → E) :
    (∫ x in q.region, τ (q.coord x) ∂periodMeasure L) =
      q.share • (∫ x in openCube d, τ x) := by
  rw [q.restrict_eq, integral_smul_measure, q.measurableEmbedding_place.integral_map]
  simp only [q.coord_place]
  rfl

theorem integral_patch (q : Patch L) {τ : X d → E} (_hτ : Continuous τ) :
    (∫ x in q.region, τ (q.coord x) ∂periodMeasure L) =
      q.share • (∫ x in openCube d, τ x) :=
  integral_patch_comp q τ

end Milton.P8
