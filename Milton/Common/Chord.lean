import Milton.Common.ChordBound
import Milton.Common.SmoothCutoff

/-!
# Correcting smooth loads on a joint
-/

noncomputable section
namespace Milton.Elastic
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem smooth_unit_bump {d : ℕ} {U : Set (X d)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ ρ : X d → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
      (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ζ,hs,hc,ht,hb,he⟩ := smooth_cutoff isCompact_singleton ho (singleton_subset_iff.mpr hx)
  have hζx : ζ x = 1 := (he x (mem_singleton _)).eq_of_nhds
  have hζ : 0 < ∫ x, ζ x := integral_pos_of_integrable_nonneg_ne_zero hs.continuous
    (hs.continuous.integrable_of_hasCompactSupport hc) (fun y => (hb y).1)
    (show ζ x ≠ 0 by rw [hζx]; exact one_ne_zero)
  refine ⟨fun y => (∫ x, ζ x)⁻¹ * ζ y, contDiff_const.mul hs, hc.mul_left,
    tsupport_mul_subset_right.trans ht, fun y => mul_nonneg (inv_pos.mpr hζ).le (hb y).1, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hζ.ne']

/-- Solve the symmetric divergence equation on a bounded open convex joint.
The same constant works simultaneously for every admissible load. -/
theorem chord_correction {d : ℕ} {U : Set (X d)}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (hc : Convex ℝ U)
    (hn : U.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X d → X d, ContDiff ℝ ∞ f →
      tsupport f ⊆ U → (∫ x, f x) = 0 →
      (∀ i j, (∫ x, x i * f x j) = (∫ x, x j * f x i)) →
      ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ U ∧
        (∀ x i, ∑ j, partialX j (fun x => (τ x).val (i,j)) x = f x i) ∧
        (∫ x, ‖τ x‖ ^ 2) ≤ C * (∫ x, ‖f x‖ ^ 2) := by
  let D : Chord.Domain d := ⟨U,ho,hb.isCompact_closure,hc,hn⟩
  obtain ⟨ρ,hρ,_,hsρ,_,hiρ⟩ := smooth_unit_bump ho hn
  obtain ⟨C,hC,h⟩ := D.correction_bound hρ hsρ
  refine ⟨C,hC,fun f hf hsf hzero hm => ?_⟩
  exact ⟨D.correction f ρ, D.correction_smooth hf hρ hm, D.correction_support hsf hsρ,
    D.correction_div hf hρ hsf hsρ hzero hiρ hm, h f hf hsf hm⟩

end Milton.Elastic
