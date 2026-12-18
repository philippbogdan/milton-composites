import Milton.P11.ScaledProfiles
import Milton.P11.Faces

/-!
One fixed transverse set, a sequence of smooth displacement tests
and a sequence of bounded-curvature stress profiles on each face.
-/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter Set
open scoped ContDiff Topology

structure Small (b : ℝ) : Prop where
  pos : 0 < b
  le : b ≤ 1/1000

theorem Small.sq (h : Small b) : b^2 ≤ b := by nlinarith [h.pos,h.le]
theorem Small.sq' (h : Small b) : b^2 ≤ b/1000 := by nlinarith [h.pos,h.le]

structure RodData (b C : ℝ) where
  small : Small b
  one : 1 ≤ C
  S : Set ℝ
  h : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  hs : ∀ j, ContDiff ℝ ∞ (h j)
  bound : ∀ j t, |h j t| ≤ 1 / ((j : ℝ) + 1)
  retained : ∀ j t, t ∈ S → deriv (h j) t = 1
  gs : ∀ j, ContDiff ℝ ∞ (g j)
  right : ∀ j t, 1-100*b ≤ t → g j t = 1/6 + (2/3)*(t-1)
  left : ∀ j t, t ≤ -1+100*b → g j t = 1/6 - (2/3)*(t+1)
  appr : ∀ j t, |t| ≤ 1+40*b → |g j t - quartic t| ≤ C*b^2
  slope : ∀ j t, |t| ≤ 1+40*b → |deriv (g j) t - (t^3+3*t)/6| ≤ C*b
  curv : ∀ j t, |deriv (deriv (g j)) t| ≤ C
  outside : ∀ j t, t ∉ Ioo (-1+100*b) (1-100*b) → deriv (deriv (g j)) t = 0
  holes : ∀ t, t ∉ S → ∀ᶠ j in atTop, deriv (deriv (g j)) t = 0

theorem rodData_available : ∃ C : ℝ, 1 ≤ C ∧ ∀ b, Small b → Nonempty (RodData b C) := by
  obtain ⟨C,hC,h⟩ := scaled_profiles
  refine ⟨C,hC,fun b hb => ?_⟩
  obtain ⟨S,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h b hb.pos hb.le
  exact ⟨⟨hb,hC,S,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩⟩

end Milton.P11
