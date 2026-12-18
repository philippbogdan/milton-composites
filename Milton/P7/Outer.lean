import Milton.P7.OuterCap
import Mathlib.Analysis.Convex.Measure

/-! The filled body of area eight seventeenths and its first field. -/

noncomputable section
namespace Milton.P7

open MeasureTheory Set Filter
open scoped Topology

lemma ae_off_frontier {s : Set Plane} (h : Convex ℝ s) :
    ∀ᵐ x : Plane, x ∉ frontier s :=
  measure_eq_zero_iff_ae_notMem.mp (h.addHaar_frontier volume)

structure Filled (O : Set Plane) (U : Fin 2 → W) : Prop where
  op : IsOpen O
  convex : Convex ℝ O
  area : volume.real O = 8/17
  inside : closure O ⊆ square
  hess : IsHess U
  localIso : ∀ᵐ z : T, z ∈ projected '' O → isoAt U z (9/34)
  extTrace : ∀ᵐ z : T, z ∉ projected '' O → trAt U z = -(8/17)

namespace Filled
variable {O : Set Plane} {U : Fin 2 → W} (h : Filled O U)

include h

lemma subset_square : O ⊆ square := subset_closure.trans h.inside

lemma subset_tile : O ⊆ tile := h.subset_square.trans square_tile

lemma bounded : Bornology.IsBounded O := tile_bounded.subset h.subset_tile

lemma nonempty : O.Nonempty := by
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  have ha := h.area
  rw [he, measureReal_empty] at ha
  norm_num at ha

lemma projected_area : volume.real (projected '' O) = 8/17 := by
  rw [Measure.real, projected_volume h.subset_tile h.op.measurableSet]
  exact h.area

end Filled

theorem outer_witness : ∃ (O : Set Plane) (U : Fin 2 → W), Filled O U := by
  obtain ⟨u⟩ := outer_solution
  let O := interior (outerClosed u)
  let F := projected '' O
  have hop : IsOpen O := isOpen_interior
  have hclosed : closure O ⊆ square :=
    (closure_minimal interior_subset (outerClosed_closed u)).trans (outerClosed_square u)
  have htile : O ⊆ tile := subset_closure.trans (hclosed.trans square_tile)
  have hm : MeasurableSet F := (projected_open _ hop).measurableSet
  let t := fun z => F.indicator (fun _ => (1:ℝ)) z - 8/17
  have ht : Measurable t := (measurable_const.indicator hm).sub measurable_const
  have htr : ∀ᵐ x : Plane, x ∈ tile → ∀ᶠ n in atTop,
      -(9/34) * lap (u.h n) (u.f n) x = t (projected x) * (u.h n)^2 := by
    filter_upwards [ae_off_frontier (outerClosed_convex u)] with x hx
    intro hxt
    by_cases h : x ∈ O
    · have he : projected x ∈ F := mem_image_of_mem _ h
      filter_upwards [u.contact (by norm_num) (outer_major projected_zero) h] with n hn
      rw [hn.lap_eq, show t (projected x) = 1 - 8/17 by simp [t, he]]
      ring
    · have hc : x ∉ outerClosed u := fun he => hx ⟨subset_closure he, h⟩
      have he : projected x ∉ F := fun h' => h ((projected_mem_iff htile hxt).mp h')
      filter_upwards [outer_free u hxt hc] with n hn
      rw [hn, show t (projected x) = 0 - 8/17 by simp [t, he]]
      ring
  have hi : ∀ᵐ x : Plane, x ∈ tile → projected x ∈ F →
      ∃ r : ℝ, -(9/34) * r = (9/34 : ℝ) ∧
        ∀ᶠ n in atTop, coordIso (u.f n) (u.h n) x r := by
    apply ae_of_all
    intro x hx h
    exact ⟨-1, by ring, u.contact (by norm_num) (outer_major projected_zero)
      ((projected_mem_iff htile hx).mp h)⟩
  obtain ⟨hz, U, hu, he, hf⟩ := u.transfer (by norm_num) (-(9/34)) ht
    (measurable_const (a := (9/34 : ℝ))) hm htr hi
  refine ⟨O, U, hop, (outerClosed_convex u).interior, ?_, hclosed, hu, ?_, ?_⟩
  · unfold t at hz
    rw [integral_sub ((integrable_const _).indicator hm) (integrable_const _),
      integral_indicator_const _ hm, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
      mul_one, one_mul, sub_eq_zero] at hz
    rwa [Measure.real, show F = projected '' O by rfl, projected_volume htile hop.measurableSet] at hz
  · simpa [F] using hf
  · filter_upwards [he] with z hz'
    intro h
    simpa [t, F, h] using hz'

end Milton.P7
