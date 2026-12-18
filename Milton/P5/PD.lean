import Milton.Targets.P5
import Milton.P5.TreeExpansion
import Mathlib.Tactic.FinCases

/-! Admissibility of the rank-one contrast tests on the positive real
domain. Both conductors are symmetric and positive definite. -/

noncomputable section
namespace Milton.P5
open Milton.Transport Milton.Planar

def probeMap (s t : ℝ) (v : V) (b : Bool) : X 2 1 →ₗ[ℝ] X 2 1 where
  toFun F _ i := F 0 i + s * (if i = 0 then F 0 1 else F 0 0) +
    (if b then t * v i * (v 0 * F 0 0 + v 1 * F 0 1) else 0)
  map_add' := by
    intro F G
    ext j i
    fin_cases i <;> cases b <;> simp <;> ring
  map_smul' := by
    intro a F
    ext j i
    fin_cases i <;> cases b <;> simp <;> ring

theorem probe_pd {s t : ℝ} (hs : 0 < s) (hs' : s < 1/2) (ht : 0 < t) (v : V) (b : Bool) :
    PD (probe s t v b) := by
  refine ⟨⟨probeMap s t v b, ?_, ?_⟩, ?_⟩
  · intro F G
    cases b <;> simp [dot, probeMap, Fin.sum_univ_two] <;> ring
  · intro F
    cases b <;> simp [dot, probeMap, Fin.sum_univ_two, probe, shear] <;> ring
  · intro F hF
    have hpos : 0 < F 0 0 ^2 + F 0 1 ^2 := by
      by_contra! h
      have h0 : F 0 0 = 0 := by nlinarith only [h, sq_nonneg (F 0 1)]
      have h1 : F 0 1 = 0 := by nlinarith only [h, sq_nonneg (F 0 0)]
      apply hF
      funext j i
      fin_cases j
      fin_cases i
      · exact h0
      · exact h1
    have hA : 0 < shear s (F 0) :=
      lt_of_lt_of_le (half_pos hpos) (Trial.shear_lower hs hs' (F 0))
    apply add_pos_of_pos_of_nonneg hA
    split
    · exact mul_nonneg ht.le (sq_nonneg _)
    · exact le_rfl

def reading {s t : ℝ} (hs : 0 < s) (hs' : s < 1/2) (ht : 0 < t) (v e : V) : Test :=
  (⟨probe s t v, probe_pd hs hs' ht v⟩, fun _ => e)

end Milton.P5
