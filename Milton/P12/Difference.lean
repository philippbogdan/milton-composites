import Milton.Defs.FiniteStrain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
Integration by parts on the unit square for continuous periodic functions.
The two centred differences commute and are skew-adjoint. This proves the
null Lagrangian identity at finite steps without any smooth approximation.
-/
noncomputable section
namespace Milton.P12
open Milton.FiniteStrain MeasureTheory Set Function
open scoped ENNReal

theorem square_pi : square = univ.pi (fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
  ext x
  simp [square, mem_pi, mem_Ico]

theorem square_meas : MeasurableSet square := by
  rw [square_pi]
  exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

@[simp] theorem volume_square : volume square = 1 := by
  rw [square_pi, volume_pi_pi]
  simp [Real.volume_Ico]

@[simp] theorem volume_real_square : volume.real square = 1 := by
  simp [measureReal_def]

instance squareFinite : IsFiniteMeasure (volume.restrict square) :=
  isFiniteMeasure_restrict.mpr (by simp)

theorem integral_const_square (c : ℝ) : (∫ _ in square, c) = c := by
  simp

theorem integrable_square {f : Point → ℝ} (hf : Continuous f) :
    IntegrableOn f square volume :=
  (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set fun _ hx =>
    ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩

theorem integral_square {f : Point → ℝ} (hf : Continuous f) :
    (∫ x in square, f x) =
      ∫ a in Ico (0 : ℝ) 1, ∫ b in Ico (0 : ℝ) 1, f ![a, b] := by
  have hi := integrable_square hf
  unfold IntegrableOn at hi
  rw [square_pi, volume_pi, Measure.restrict_pi_pi] at hi ⊢
  have hp := MeasurePreserving.symm _ (measurePreserving_finTwoArrow
    (volume.restrict (Ico (0 : ℝ) 1)))
  rw [← hp.integral_comp' f]
  exact integral_prod _ (hp.integrable_comp_of_integrable hi)

/-- Periodicity on the universal cover. -/
def Per (f : Point → ℝ) : Prop :=
  ∀ (n : Fin 2 → ℤ) (x : Point), f (x + fun i => (n i : ℝ)) = f x

private theorem shift_one {f : ℝ → ℝ} (hp : Periodic f 1) (v : ℝ) :
    (∫ a in Ico (0 : ℝ) 1, f (a + v)) = ∫ a in Ico (0 : ℝ) 1, f a := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hp.intervalIntegral_add_eq v 0

private theorem Per.fst {f : Point → ℝ} (hp : Per f) (b : ℝ) :
    Periodic (fun a => f ![a, b]) 1 := by
  intro a
  have he : ![a, b] + (fun i => ((![1, 0] : Fin 2 → ℤ) i : ℝ)) = ![a + 1, b] := by
    ext i
    fin_cases i <;> simp
  have h := hp ![1, 0] ![a, b]
  rw [he] at h
  exact h

private theorem Per.snd {f : Point → ℝ} (hp : Per f) (a : ℝ) :
    Periodic (fun b => f ![a, b]) 1 := by
  intro b
  have he : ![a, b] + (fun i => ((![0, 1] : Fin 2 → ℤ) i : ℝ)) = ![a, b + 1] := by
    ext i
    fin_cases i <;> simp
  have h := hp ![0, 1] ![a, b]
  rw [he] at h
  exact h

theorem Per.integral_shift {f : Point → ℝ} (hp : Per f) (hf : Continuous f) (v : Point) :
    (∫ x in square, f (x + v)) = ∫ x in square, f x := by
  rw [integral_square (f := fun x => f (x + v)) (by fun_prop), integral_square hf]
  let g := fun a : ℝ => ∫ b in Ico (0 : ℝ) 1, f ![a, b]
  have hg : Periodic g 1 := by
    intro a
    exact integral_congr_ae (ae_of_all _ fun b => hp.fst b a)
  refine Eq.trans ?_ (shift_one hg (v 0))
  apply integral_congr_ae
  filter_upwards with a
  have he (b : ℝ) : ![a, b] + v = ![a + v 0, b + v 1] := by
    ext i
    fin_cases i <;> rfl
  simp only [he]
  exact shift_one (hp.snd (a + v 0)) (v 1)

/-- Centred difference at a real step. Zero is excluded only when passing to the limit. -/
def diff (t : ℝ) (v : Point) (f : Point → ℝ) (x : Point) : ℝ :=
  (f (x + t • v) - f (x + t • (-v))) / (2 * t)

variable {f g : Point → ℝ}

theorem cont_diff (t : ℝ) (v : Point) (hf : Continuous f) :
    Continuous (diff t v f) := by
  unfold diff
  fun_prop

theorem Per.diff_per (hp : Per f) (t : ℝ) (v : Point) :
    Per (diff t v f) := by
  intro n x
  unfold diff
  rw [add_right_comm x _ (t • v), add_right_comm x _ (t • (-v)), hp, hp]

theorem Per.integral_diff (hp : Per f) (hf : Continuous f) (t : ℝ) (v : Point) :
    (∫ x in square, diff t v f x) = 0 := by
  unfold diff
  rw [integral_div, integral_sub (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      hp.integral_shift hf, hp.integral_shift hf, sub_self, zero_div]

private theorem Per.pair_shift (hp : Per f) (hq : Per g) (hf : Continuous f)
    (hg : Continuous g) (v : Point) :
    (∫ x in square, f (x + v) * g x) = ∫ x in square, f x * g (x + -v) := by
  have h : Per (fun x => f x * g (x + -v)) := by
    intro n x
    dsimp only
    rw [hp, add_right_comm x _ (-v), hq]
  simpa only [add_neg_cancel_right] using h.integral_shift (by fun_prop) v

theorem Per.integral_parts (hp : Per f) (hq : Per g) (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) (v : Point) :
    (∫ x in square, diff t v f x * g x) = -(∫ x in square, f x * diff t v g x) := by
  simp only [diff, div_mul_eq_mul_div, ← mul_div_assoc, sub_mul, mul_sub]
  rw [integral_div, integral_div,
      integral_sub (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      integral_sub (integrable_square (by fun_prop)) (integrable_square (by fun_prop)),
      hp.pair_shift hq hf hg, hp.pair_shift hq hf hg, smul_neg, neg_neg]
  ring

theorem diff_comm (t : ℝ) (v w : Point) (f : Point → ℝ) :
    diff t v (diff t w f) = diff t w (diff t v f) := by
  ext x
  unfold diff
  rw [add_right_comm x (t • v) (t • w), add_right_comm x (t • v) (t • (-w)),
      add_right_comm x (t • (-v)) (t • w), add_right_comm x (t • (-v)) (t • (-w))]
  ring

theorem Per.integral_cross (hp : Per f) (hq : Per g) (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) (v w : Point) :
    (∫ x in square, diff t v f x * diff t w g x) =
    ∫ x in square, diff t w f x * diff t v g x := by
  rw [hp.integral_parts (hq.diff_per t w) hf (cont_diff t w hg),
      hp.integral_parts (hq.diff_per t v) hf (cont_diff t v hg), diff_comm t v w]

end Milton.P12
