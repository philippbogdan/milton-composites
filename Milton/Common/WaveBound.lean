import Milton.Common.Periodic.Wave
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The reciprocal map recovers each integer frequency on the corresponding
period vector. Cauchy-Schwarz then separates every nonzero frequency
from the origin, with a bound depending only on the lattice.
-/

noncomputable section
namespace Milton.Elastic
variable {d : ℕ}

theorem waveVector_apply (L : Lattice d) (k : Fin d → ℤ) (x : X d) :
    ∑ j, waveVector L k j * x j = ∑ i, (k i : ℝ) * L.symm x i := by
  have hx : ∑ j, (x j) • (Pi.single j 1 : X d) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change ∑ j, (∑ i, (k i : ℝ) * L.symm (Pi.single j 1) i) * x j = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (k i : ℝ) * (L.symm (∑ j, (x j) • (Pi.single j 1 : X d))) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm _ (x j)]
    _ = _ := by rw [hx]

theorem waveVector_period (L : Lattice d) (k : Fin d → ℤ) (i : Fin d) :
    ∑ j, waveVector L k j * L (Pi.single i 1) j = k i := by
  rw [waveVector_apply, L.symm_apply_apply]
  simp [Pi.single_apply]

theorem waveVector_lower (L : Lattice d) :
    ∃ r : ℝ, 0 < r ∧ ∀ k ≠ 0, r ≤ ∑ j, (waveVector L k j)^2 := by
  let a : Fin d → ℝ := fun i => ∑ j, (L (Pi.single i 1) j)^2
  have ha : ∀ i, 0 ≤ a i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA : 0 < 1 + ∑ i, a i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => ha i)
  refine ⟨1 / (1 + ∑ i, a i), one_div_pos.mpr hA, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi' : 1 ≤ |(k i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show k i ≠ 0 from hi)
  apply (div_le_iff₀ hA).mpr
  calc
    1 ≤ (k i : ℝ)^2 := by nlinarith [sq_abs (k i : ℝ)]
    _ = (∑ j, waveVector L k j * L (Pi.single i 1) j)^2 :=
      congrArg (· ^ 2) (waveVector_period L k i).symm
    _ ≤ (∑ j, (waveVector L k j)^2) * a i :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact le_trans (Finset.single_le_sum (f := a) (fun j _ => ha j)
        (Finset.mem_univ i)) (le_add_of_nonneg_left zero_le_one)

end Milton.Elastic
