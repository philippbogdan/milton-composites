import Milton.Defs.P3

/-!
Real weights and binary phase indicators on the common probability torus.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

def bit (A : Set T) (x : T) : ℝ := if x ∈ A then 1 else 0

theorem bit_range (A : Set T) (x : T) : bit A x ∈ Icc (0 : ℝ) 1 := by
  unfold bit
  split <;> simp

theorem bit_eq_indicator (A : Set T) : bit A = A.indicator (fun _ => (1 : ℝ)) := by
  funext x
  by_cases hx : x ∈ A <;> simp [bit, hx]

theorem bit_integrable {A : Set T} (ha : MeasurableSet A) :
    Integrable (bit A) := by
  rw [bit_eq_indicator]
  exact (integrable_const _).indicator ha

theorem bit_integral {A : Set T} (ha : MeasurableSet A) :
    (∫ x : T, bit A x) = volume.real A := by
  rw [bit_eq_indicator, integral_indicator ha, setIntegral_const]
  simp

theorem bit_mul_integrable {A : Set T} (ha : MeasurableSet A) {g : T → ℝ}
    (hg : Integrable g) : Integrable (fun x => bit A x * g x) := by
  have e : (fun x => bit A x * g x) = A.indicator g := by
    funext x
    by_cases h : x ∈ A <;> simp [bit, h]
  rw [e]
  exact hg.indicator ha

theorem continuous_int {g : T → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem real_int (p : C(T, ℂ)) : Integrable (fun x => (p x).re) :=
  continuous_int (Complex.continuous_re.comp p.continuous)

end Milton.P3
