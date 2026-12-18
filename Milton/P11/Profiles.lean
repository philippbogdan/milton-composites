import Milton.P11.Modify
import Milton.P11.Sawtooth

/-!
One closed support and one sequence of sawtooth functions work for all
the selected potentials. Curvatures stay bounded by two on the entire
real line. Once a point is outside the support, the curvature vanishes
there from some stage onward.
-/
noncomputable section
namespace Milton.P11

open MeasureTheory Filter
open scoped ContDiff

theorem profiles :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (a b ε : ℝ), a < b → b - a ≤ 4 → 0 < ε →
    ∃ (S : Set ℝ) (h : ℕ → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (h j)) ∧
      (∀ j t, |h j t| ≤ 1 / ((j : ℝ) + 1)) ∧
      (∀ j t, t ∈ S → deriv (h j) t = 1) ∧
      ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
        (∀ t, t ∉ Set.Ioo a b → deriv (deriv f) t = 0) →
        (∀ t, |deriv (deriv f) t| ≤ 1) →
        ∃ g : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
          (∀ j t, t ∉ Set.Ioo a b → g j t = f t) ∧
          (∀ j t, |g j t - f t| ≤ ε) ∧
          (∀ j t, |deriv (g j) t - deriv f t| ≤ ε) ∧
          (∀ j t, |deriv (deriv (g j)) t| ≤ C) ∧
          (∀ t, t ∉ S → ∀ᶠ j in atTop, deriv (deriv (g j)) t = 0) := by
  refine ⟨2,by norm_num,?_⟩
  intro a b ε hab hl he
  let δ := min ((b-a)/1000) (ε/1000)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨S,h,p,h₁,h₂,h₃,hp,hpr,hpo,hm,hz⟩ := masks a b δ hab hδ
  exact ⟨S,h,h₁,h₂,h₃,Profile.for_masks hab hl hδ (min_le_left _ _) (min_le_right _ _)
    hp hpr hpo hm hz⟩

end Milton.P11
