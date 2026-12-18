import Milton.Defs.P4
import Mathlib.Analysis.Real.Sqrt

/-!
Two positive readings at 1+1/b and 1+2/b. A reading is the effective
trace divided by three. The tested fraction of the first phase is 1-b.
-/

noncomputable section
namespace Milton.P4

def high (b c : ℝ) (hb : 0 < b) (hc : 0 < c) : Ratio :=
  ⟨1 + c / b, add_pos one_pos (div_pos hc hb)⟩

def score (b t s₁ s₂ : ℝ) : ℝ :=
  (1 - 6 * (1 + t)^2 * (1 - (s₁ - 1) * b / (1 - b)) +
    (3 / 2) * (1 + 2 * t)^2 * (1 - (s₂ - 1) * b / ((1 - b) * 2))) / b

def floorValue (t : ℝ) : ℝ := (3*t - 1) * (1 - 2*t)

open MeasureTheory Filter
open scoped Topology Milton.P6

def slope (K : Ratio → ℝ) (f : ℝ) : Prop :=
  Tendsto (fun z : Ratio => (K z - 1) / (z.val - 1)) (𝓝[>] (⟨1, show (0 : ℝ) < 1 from one_pos⟩ : Ratio)) (𝓝 f)

def low (b : ℝ) (hb : 0 < b) : Ratio := ⟨1 + b^4, add_pos one_pos (pow_pos hb 4)⟩

def weak (b : ℝ) (hb : 0 < b) (K : Ratio → ℝ) : ℝ :=
  3 * (K (low b hb) - 1 - (1 - b) * b^4 + (1 - b) * b * (b^4)^2 / 3) /
    (b^2 * (b^4)^3)

/-- At every prescribed power of the desired gap we can choose an even smaller
minority fraction. The weak reading checks the third Taylor coefficient. -/
def Witness : Prop :=
  ∀ N : ℕ, 0 < N → ∀ ε : ℝ, 0 < ε →
    ∃ x b t β : ℝ, ∃ S K, ∃ hb : 0 < b,
      0 < x ∧ x < ε ∧ x < 1 ∧ b ≤ x^N ∧ 1/3 < t ∧ t < 1/2 ∧
      specimen S K ∧ volume.real S = 1 - b ∧ slope K (1 - b) ∧
      score b t (K (high b 1 hb one_pos)) (K (high b 2 hb (by norm_num))) ≤ β ∧
      β + x ≤ floorValue t ∧ t + β - Real.sqrt b ≤ weak b hb K

end Milton.P4
