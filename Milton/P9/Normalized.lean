import Milton.P9.Bars

/-!
# Normalized straight joints

The correction has compact support strictly inside the reference cube.
On a neighborhood of its ends the full stress is the given pressure on
each transverse section. The fixed joint admits arbitrarily small
bending costs on a single closed set with finite surface measure.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Filter
open scoped ContDiff ENNReal
variable {d : ℕ}

def background (i : Fin d) (p : ℝ → ℝ) (x : X d) : V d :=
  (∏ j ∈ Finset.univ.erase i, p (x j)) •
    sym (fun j k => (Pi.single i (1:ℝ) : X d) j * (Pi.single i (1:ℝ) : X d) k)

structure LocalCorrection (σ : Field d) : Prop where
  smooth : ContDiff ℝ ∞ σ
  inside : tsupport σ ⊆ interior (barBox d)
  div : ∀ x j, divStress σ x j = 0
  mean : (∫ x, σ x) = 0

structure JointSet (i : Fin d) (J : Set (X d)) : Prop where
  closed : IsClosed J
  inside : J ⊆ barBox d
  lateral : ∀ x ∈ J, ∀ k ≠ i, |x k| < 1

structure FiniteJoint (i : Fin d) (p : ℝ → ℝ) (J : Set (X d))
    (σ : Field d) (C : ℝ) : Prop where
  shape : JointSet i J
  correct : LocalCorrection σ
  bound : ∀ x, ‖σ x‖ ≤ C
  vanishes : ∀ x ∈ barBox d \ J, background i p x + σ x = 0

structure FixedJoint (i : Fin d) (p : ℝ → ℝ) (J : Set (X d))
    (σ : ℕ → Field d) (C : ℝ) : Prop where
  shape : JointSet i J
  finite : Measure.hausdorffMeasure ((d:ℝ)-1) (frontier J) < ⊤
  correct : ∀ n, LocalCorrection (σ n)
  bound : ∀ n, (∫ x, ‖σ n x‖^2) ≤ C
  cauchy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∫ x, ‖σ n x - σ m x‖^2) ≤ ε
  vanishes : ∀ x ∈ barBox d \ J, ∀ᶠ n in atTop, background i p x + σ n x = 0
  bend : ∀ v : X d, v i = 0 → ∀ ε : ℝ, 0 < ε → ∃ u : X d → X d,
    ContDiff ℝ ∞ u ∧ (∀ x, x i ≤ -3/4 → u x = 0) ∧
    (∀ x, 3/4 ≤ x i → u x = v) ∧
    (∫ x in J, ‖sym (jac u x)‖^2) ≤ ε

end Milton.P9
