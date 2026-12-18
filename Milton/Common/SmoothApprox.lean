import Milton.Common.FieldApproximation
import Milton.Common.Mollification

/-!
# Smooth density for physical periodic fields

The same mollifiers apply to every load and respect the extreme phase
on compact subsets of its interior. No assumption on the regularity of
the cell boundary is needed for density.
-/

noncomputable section
namespace Milton.Elastic

open MeasureTheory
open scoped ContDiff
variable {d : ℕ}

theorem smoothing_exists (L : Lattice d) : ∃ k, Smoothing L k := by
  obtain ⟨k,hk,h⟩ := periodic_mollifiers L
  exact ⟨k, fun n => (hk n).1, fun n => (hk n).2.1, fun n => (hk n).2.2.2,
    fun f hf hp => (h f hf hp).1, fun f hf hp => (h f hf hp).2.1,
    fun f hf hp => (h f hf hp).2.2⟩

theorem stress_smooth_dense {c : Cell d} {H : V d} {y : Field d}
    (hy : stress c H y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Field d, ContDiff ℝ ∞ z ∧ periodic c.lattice z ∧
      (∫ x, z x ∂c.avg) = H ∧
      (∀ x i, ∑ j, partialX j (fun x => (z x).val (i,j)) x = 0) ∧
      (∫ x, ‖z x - y x‖ ^ 2 ∂c.avg) ≤ ε := by
  obtain ⟨k,hk⟩ := smoothing_exists c.lattice
  exact hk.smooth_stress hy hε

theorem strain_smooth_dense {c : Cell d} {H : V d} {z : Field d}
    (hz : strain c H z) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ periodic c.lattice w ∧
      (∫ x, ‖(H + sym (jac w x)) - z x‖^2 ∂c.avg) ≤ ε := by
  obtain ⟨k,hk⟩ := smoothing_exists c.lattice
  obtain ⟨n,hn⟩ := ((hk.field_approx hz.1).eventually (gt_mem_nhds hε)).exists
  obtain ⟨w,hs,hp,he⟩ := hk.field_strain hz n
  refine ⟨w,hs,hp,?_⟩
  simp_rw [← he]
  exact hn.le

end Milton.Elastic
