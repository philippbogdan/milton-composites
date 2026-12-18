import Milton.P2.Tree
import Milton.Targets.P2
import Mathlib.Analysis.Convex.Hull

/-!
The separating reading is continuous for pointwise convergence. It remains
valid under convex mixing and joint limits of the fraction and all powers.
-/
noncomputable section
namespace Milton.P2
open Milton.Transport Milton.Planar

abbrev Power := X 2 2 → ℝ

def joint (M : ℝ) : Set (ℝ × Power) :=
  {z | ∃ T : Tree 2, T.Valid ∧ z = (T.frac, treePower T (phase M))}

/-- A closed half-space contains every tree with its own fraction. -/
theorem joint_gap {M : ℝ} (hM : 1 ≤ M) {z : ℝ × Power}
    (hz : z ∈ closure (convexHull ℝ (joint M))) :
    c₀ + 5/10^7*t^3 ≤ z.2 u - z.2 v + k*z.1 := by
  let S := {z : ℝ × Power | c₀ + 5/10^7*t^3 ≤ z.2 u - z.2 v + k*z.1}
  have hc : IsClosed S := by
    apply isClosed_le continuous_const
    exact (((continuous_apply u).comp continuous_snd).sub
      ((continuous_apply v).comp continuous_snd)).add (continuous_const.mul continuous_fst)
  have hv : Convex ℝ S := by
    intro x hx y hy α β hα hβ he
    change c₀ + 5/10^7*t^3 ≤ x.2 u - x.2 v + k*x.1 at hx
    change c₀ + 5/10^7*t^3 ≤ y.2 u - y.2 v + k*y.1 at hy
    change c₀ + 5/10^7*t^3 ≤
      (α*x.2 u + β*y.2 u) - (α*x.2 v + β*y.2 v) + k*(α*x.1 + β*y.1)
    linarith only [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ,
      congrArg (fun r => r*(c₀ + 5/10^7*t^3)) he]
  have hsub : joint M ⊆ S := by
    rintro _ ⟨T,hT,rfl⟩
    exact tree_gap M hM T hT
  exact closure_minimal (convexHull_min hsub hv) hc hz

/-- In particular the power limit at exactly the prescribed fraction
obeys the same inequality. -/
theorem fixed_gap {M : ℝ} (hM : 1 ≤ M) {P : Power}
    (hp : P ∈ closure {Q | ∃ T : Tree 2, T.Valid ∧ T.frac = f₀ ∧
      Q = treePower T (phase M)}) :
    c₀ + 5/10^7*t^3 ≤ P u - P v + k*f₀ := by
  apply joint_gap hM (z := (f₀,P))
  have hc : Continuous (fun Q : Power => (f₀,Q)) := continuous_const.prodMk continuous_id
  have hsub : {Q | ∃ T : Tree 2, T.Valid ∧ T.frac = f₀ ∧ Q = treePower T (phase M)} ⊆
      (fun Q : Power => (f₀,Q)) ⁻¹' closure (convexHull ℝ (joint M)) := by
    rintro _ ⟨T,hT,hf,rfl⟩
    exact subset_closure (subset_convexHull ℝ (joint M) ⟨T,hT,by rw [hf]⟩)
  exact closure_minimal hsub (isClosed_closure.preimage hc) hp

theorem separated {M : ℝ} (hM : 1 ≤ M) {P : Power}
    (hp : P u - P v + k*f₀ ≤ c₀ + 1/10^7*t^3) :
    P ∉ closure {Q | ∃ T : Tree 2, T.Valid ∧ T.frac = f₀ ∧
      Q = treePower T (phase M)} := by
  intro hm
  have h := (fixed_gap hM hm).trans hp
  exact (by norm_num [t] : ¬ (5 : ℝ)/10^7*t^3 ≤ 1/10^7*t^3) (le_of_add_le_add_left h)

end Milton.P2
