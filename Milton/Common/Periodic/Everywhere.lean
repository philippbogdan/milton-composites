import Milton.Defs.Elastic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! A periodic property holding on almost all of one parallelepiped
holds on almost all of physical space. No measurability of the
property itself or boundedness of the observation set is required. -/

noncomputable section
namespace Milton.Elastic

open MeasureTheory Set

variable {d : ℕ} {L : Lattice d}

theorem periodic.ae_volume {p : X d → Prop} (hp : periodic L p)
    (h : ∀ᵐ x ∂periodMeasure L, p x) : ∀ᵐ x ∂volume, p x := by
  let s := {x | ¬ p x}
  let Q := Icc (0 : X d) (fun _ => (1:ℝ))
  have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hn : volume (L ⁻¹' s ∩ Q) = 0 := by
    rw [ae_iff] at h
    change periodMeasure L s = 0 at h
    rw [periodMeasure, hL.map_apply, Measure.restrict_apply' measurableSet_Icc] at h
    exact h
  let B := L '' (L ⁻¹' s ∩ Q)
  have hB : volume B = 0 := by
    unfold B
    rw [Measure.addHaar_image_continuousLinearEquiv, hn, mul_zero]
  let a (n : Fin d → ℤ) := L (fun i => (n i:ℝ))
  have hz (n : Fin d → ℤ) :
      volume ((fun x => x + a n) ⁻¹' B) = 0 :=
    (measurePreserving_add_right volume (a n)).quasiMeasurePreserving.preimage_null hB
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hz)
  intro x hx
  let n : Fin d → ℤ := fun i => -⌊L.symm x i⌋
  have hEq : L (L.symm x + fun i => (n i:ℝ)) = x + a n := by
    rw [map_add, L.apply_symm_apply]
  apply mem_iUnion.mpr
  refine ⟨n,L.symm x + (fun i => (n i:ℝ)),⟨?_,?_⟩,hEq⟩
  · change ¬ p (L (L.symm x + fun i => (n i:ℝ)))
    rw [hEq, show p (x + a n) = p x from hp n x]
    exact hx
  · constructor
    · intro i
      simp only [Pi.zero_apply, Pi.add_apply, n, Int.cast_neg, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (Int.floor_le _)
    · intro i
      simp only [Pi.add_apply, n, Int.cast_neg, ← sub_eq_add_neg]
      linarith only [Int.lt_floor_add_one (L.symm x i)]
end Milton.Elastic
