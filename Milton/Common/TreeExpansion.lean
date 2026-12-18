import Milton.Common.TreeCorrector
import Mathlib.Tactic.LinearCombination

/-!
A uniform cubic approximation to the power of a finite tree. The trial
field is exact through first order. The remaining energy error is bounded
by completing squares in each leaf. No compactness in the rank is used.
-/
noncomputable section
namespace Milton.Transport.Tree

variable {d m : ℕ} {T : Tree d}
variable {A B : Form d m} {L : Bool → X d m → ℝ} {τ C : ℝ}

/-- At every leaf the excess power pays for the second-order residual. -/
private theorem trial_leaf
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hL : ∀ l x, L l x = A x x + τ * (if l then 1 else 0) * B x x)
    (hy : ∀ l D H, 0 ≤ L l D - 2 * (if l then 1 else 0) * B H D + C * A H H)
    (l : Bool) (E H D : X d m) :
    L l (E - τ • H) +
      2 * (A E D + τ * ((if l then 1 else 0) * B E D - A H D)) -
      C * τ^4 * A H H ≤ L l (E - τ • H + D) := by
  have h := hy l D ((τ^2) • H)
  simp only [hL, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hA D E, hA D H, hB D E, hB D H] at h ⊢
  linear_combination h

private theorem trial_value
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hL : ∀ l x, L l x = A x x + τ * (if l then 1 else 0) * B x x)
    {E : X d m} {H : T.Leaf → X d m} (hc : T.Compatible 0 H)
    (hs : T.avg (fun i => A (H i) (H i)) = T.avg (fun i => T.chi i * B E (H i))) :
    T.avg (fun i => L (T.label i) (E - τ • H i)) =
      A E E + τ * T.frac * B E E - τ^2 * T.avg (fun i => T.chi i * B E (H i)) +
        τ^3 * T.avg (fun i => T.chi i * B (H i) (H i)) := by
  have heq : (fun i => L (T.label i) (E - τ • H i)) = fun i =>
      A E E - (2*τ) * A E (H i) + τ^2 * A (H i) (H i) + (τ * B E E) * T.chi i -
      (2*τ^2) * (T.chi i * B E (H i)) + τ^3 * (T.chi i * B (H i) (H i)) := by
    funext i
    simp only [hL, chi, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hA (H i) E, hB (H i) E]
    ring
  rw [heq]
  simp only [avg_add, avg_sub, avg_smul, avg_const, avg_chi, hc.avg_linear, map_zero, hs]
  ring

/-- One estimate for all normals, weights, and depths. The second and third
moments are stated as leaf averages to allow arbitrary coupled contrasts. -/
theorem power_expansion
    (hT : T.Valid) (E : X d m) (N : (Fin d → ℝ) → X d m)
    (hN : ∀ n : Fin d → ℝ, (∑ i, n i ^ 2) = 1 → ∃ a, N n = rankOne n a)
    (hn : ∀ n : Fin d → ℝ, (∑ i, n i ^ 2) = 1 → ∀ a,
      A (N n) (rankOne n a) = B E (rankOne n a))
    (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hL : ∀ l x, L l x = A x x + τ * (if l then 1 else 0) * B x x)
    (hy : ∀ l D H, 0 ≤ L l D - 2 * (if l then 1 else 0) * B H D + C * A H H) :
    let H := T.corrector N
    let μ := T.avg (fun i => T.chi i * B E (H i))
    let K := T.avg (fun i => T.chi i * B (H i) (H i))
    let P := A E E + τ * T.frac * B E E - τ^2 * μ + τ^3 * K
    P - C * τ^4 * μ ≤ treePower T L E ∧ treePower T L E ≤ P := by
  let H := T.corrector N
  have hc : T.Compatible 0 H := compatible_corrector hT hN
  have hs : ∀ {D : T.Leaf → X d m}, T.Compatible 0 D →
      T.avg (fun i => A (H i) (D i)) = T.avg (fun i => T.chi i * B E (D i)) := by
    intro D hD
    simpa only [H, map_zero, mul_zero, sub_zero] using
      corrector_stationary hT A (B E) hn hD
  have hu : T.Compatible E (fun i => E - τ • H i) := by
    simpa only [smul_zero, sub_zero] using (T.compatible_const E).sub (hc.smul τ)
  dsimp only
  rw [← trial_value hA hB hL hc (hs hc)]
  constructor
  · apply le_treePower
    intro u h
    let D := fun i => u i - (E - τ • H i)
    have hD : T.Compatible 0 D := by simpa only [D, sub_self] using h.sub hu
    have hi : ∀ i, L (T.label i) (E - τ • H i) +
        2 * (A E (D i) + τ * (T.chi i * B E (D i) - A (H i) (D i))) -
        C * τ^4 * A (H i) (H i) ≤ L (T.label i) (u i) := by
      intro i
      have h' := trial_leaf hA hB hL hy (T.label i) E (H i) (D i)
      rwa [show E - τ • H i + D i = u i by exact add_sub_cancel _ _] at h'
    have hav := avg_mono hT hi
    simp only [avg_add, avg_sub, avg_smul, hD.avg_linear, map_zero, hs hc, hs hD,
      sub_self, mul_zero, add_zero] at hav
    exact hav
  · have hpos : ∀ l x, 0 ≤ L l x := by
      intro l x
      simpa only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero, add_zero] using hy l x 0
    exact treePower_le hT hpos hu

end Milton.Transport.Tree
