import Milton.Common.Slab
import Milton.Common.Periodic.Model
import Mathlib.Tactic.Ring

/-!
Adjoin two physical cells along an integer phase surface.  Among its
translates choose a cut which retains the exact target fraction.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic MeasureTheory Set Filter
open scoped Classical

variable {d : ℕ} {k : Frequency d} {t : ℝ}

def splice (W Z : Density d) (L : Set (T d)) : Density d :=
  fun σ x F => if x ∈ L then W σ x F else Z σ x F

def ClosedMix (A B R : Family d) (t : ℝ) : Prop :=
  ∀ W Z, A W → B Z → ∀ k : Frequency d, k ≠ 0 →
    ∃ s : UnitAddCircle, R (splice W Z (slab k t s))

theorem crystal_closedMix (C S : Tensor d) (t : ℝ) :
    ClosedMix (crystal C S) (crystal C S) (crystal C S) t := by
  rintro _ _ ⟨R, hr, hm, rfl⟩ ⟨R', hr', hm', rfl⟩ k _
  let L := slab k t 0
  refine ⟨0, L.piecewise R R', ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ L
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact hr _
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact hr' _
  · intro i j
    have hl : MeasurableSet L := measurableSet_slab k t 0
    have ha : AEStronglyMeasurable
        (L.piecewise (fun x => R x i j) (fun x => R' x i j)) volume :=
      AEStronglyMeasurable.piecewise hl.nullMeasurableSet
        (hm i j).restrict (hm' i j).restrict
    convert ha using 1
    funext x
    by_cases h : x ∈ L <;> simp [piecewise, h]
  · funext σ x F
    by_cases h : x ∈ slab k t 0 <;> simp [splice, piecewise, L, h]

def joined (L A B : Set (T d)) : Set (T d) :=
  (L ∩ A) ∪ (Lᶜ ∩ B)

theorem nullMeasurableSet_joined {L A B : Set (T d)} (hL : MeasurableSet L)
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) :
    NullMeasurableSet (joined L A B) volume :=
  (hL.nullMeasurableSet.inter hA).union (hL.compl.nullMeasurableSet.inter hB)

def mark (A : Set (T d)) : T d → ℝ := A.indicator (fun _ => 1)

theorem integral_mark {A : Set (T d)} (hA : NullMeasurableSet A volume) :
    ∫ x, mark A x = volume.real A := by
  unfold mark
  rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]

theorem integrable_mark {A : Set (T d)} (hA : NullMeasurableSet A volume) :
    Integrable (mark A) volume := (integrable_const _).indicator₀ hA

theorem joined_volume (hk : k ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Set (T d)} (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) :
    ∃ s, volume.real (joined (slab k t s) A B) =
      t * volume.real A + (1-t) * volume.real B := by
  have hi := integrable_mark hA
  have hj := integrable_mark hB
  obtain ⟨s, hs⟩ := exists_shift hk ht (hi.sub hj)
  let L := slab k t s
  have hm : MeasurableSet L := measurableSet_slab k t s
  have he : mark (joined L A B) = fun x => L.indicator (mark A - mark B) x + mark B x := by
    funext x
    by_cases hx : x ∈ L <;> simp [mark, indicator_apply, joined, hx]
  refine ⟨s, ?_⟩
  rw [← integral_mark (nullMeasurableSet_joined hm hA hB), he,
    integral_add ((hi.sub hj).indicator hm) hj]
  change slabAverage k t (mark A - mark B) s + (∫ x, mark B x) = _
  rw [hs]
  simp only [Pi.sub_apply, integral_sub hi hj, integral_mark hA, integral_mark hB]
  ring

theorem twoPhase_closedMix (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f g : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ClosedMix (twoPhase d κ₁ μ₁ κ₂ μ₂ f) (twoPhase d κ₁ μ₁ κ₂ μ₂ g)
      (twoPhase d κ₁ μ₁ κ₂ μ₂ (t*f+(1-t)*g)) t := by
  rintro _ _ ⟨A, hA, hAf, rfl⟩ ⟨B, hB, hBg, rfl⟩ k hk
  obtain ⟨s, hs⟩ := joined_volume hk ht hA hB
  refine ⟨s, joined (slab k t s) A B,
    nullMeasurableSet_joined (measurableSet_slab k t s) hA hB,
    by rw [hs, hAf, hBg], ?_⟩
  funext σ x F
  by_cases h : x ∈ slab k t s <;> simp [splice, joined, h]

end Milton.Bounds
