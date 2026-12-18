import Milton.P6.Pattern
import Milton.P6.Cell

/-!
At the root the parent is the entire periodic cell. Correct the trial
fields there, without changing the chosen sets or the prescribed loads.
-/
noncomputable section
namespace Milton.P6

open MeasureTheory Filter Set
open scoped Topology

/-- A single sequence of nested periodic layers works simultaneously
at every admissible contrast and for all complex mean fields. -/
theorem material (t : Tree) (ht : valid t) :
    ∃ s : Regions, Pattern t (Equiv.refl _) (fun _ => univ) s (fun n => n) ∧
      (∀ n, MeasurableSet (s n) ∧ volume.real (s n) = frac t) ∧
      ∀ z : ℂ, slit z → ∀ e : Vec3, ∃ E J : ℕ → W,
        (∀ n, Solves (s n) z e (E n) (J n)) ∧
        ∀ i, Tendsto (fun n => mean (J n) i) atTop (𝓝 (eval t z i * e i)) := by
  have hv : volume.real (univ : Set T) = 1 := by simp [measureReal_def]
  obtain ⟨s, h⟩ := build t ht (Equiv.refl _) (fun _ => univ) (fun n => n)
    (fun _ => MeasurableSet.univ) (fun _ => hv.symm ▸ zero_lt_one)
  refine ⟨s, h.shape, fun n => ⟨h.meas n, by simpa only [hv, mul_one] using h.fraction n⟩, ?_⟩
  intro z hz e
  obtain ⟨X, Y, htr⟩ := h.trials z hz e
  refine correct s h.meas z hz e (responseIn t (Equiv.refl _) z e) X Y htr.law ?_ ?_ ?_
  · simpa only [block_univ] using htr.grad
  · simpa only [block_univ] using htr.div
  · intro n i
    simpa only [hv, Complex.ofReal_one, one_mul] using htr.average n i

/-- Forgetting the extra geometric information gives the stated
realization criterion. -/
theorem realizes (t : Tree) (ht : valid t) : Realizes t := by
  obtain ⟨s, _, h⟩ := material t ht
  exact ⟨s, h⟩

end Milton.P6
