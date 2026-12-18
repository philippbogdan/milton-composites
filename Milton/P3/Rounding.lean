import Milton.P3.Quantile
import Milton.P3.Indicators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One quantile for the entire experiment. Choosing one quantile per reading
would allow incompatible geometries.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

/-- At the same mass, the lowest-cost binary filling beats any relaxed weight. -/
theorem round_weight (g : T → ℝ) (hg : Continuous g) {f : ℝ} (hf : f ∈ Icc 0 1)
    {p : C(T, ℂ)} (hp : Mask f p) :
    ∃ A : Set T, MeasurableSet A ∧ volume.real A = f ∧
      (∫ x : T, bit A x * g x) ≤ ∫ x : T, (p x).re * g x := by
  obtain ⟨A,t,ha,hfA,hL,hU⟩ := sublevel g hg hf
  have hcmp (x : T) : bit A x * (g x - t) ≤ (p x).re * (g x - t) := by
    by_cases hx : x ∈ A
    · have hgx : g x ≤ t := hU hx
      exact mul_le_mul_of_nonpos_right (by simpa [bit, hx] using (hp.2.1 x).2)
        (sub_nonpos.mpr hgx)
    · have hgx : t ≤ g x := not_lt.mp (fun h => hx (hL h))
      exact mul_le_mul_of_nonneg_right (by simpa [bit, hx] using (hp.2.1 x).1)
        (sub_nonneg.mpr hgx)
  have hg' := continuous_int hg
  have hwb := bit_mul_integrable ha hg'
  have hwp : Integrable (fun x => (p x).re * g x) := continuous_int ((Complex.continuous_re.comp p.continuous).mul hg)
  have hmono : (∫ x : T, bit A x * g x - bit A x * t) ≤
      ∫ x : T, (p x).re * g x - (p x).re * t :=
    integral_mono (hwb.sub ((bit_integrable ha).mul_const t))
      (hwp.sub ((real_int p).mul_const t)) (fun x => by simpa only [mul_sub] using hcmp x)
  rw [integral_sub hwb ((bit_integrable ha).mul_const t),
    integral_sub hwp ((real_int p).mul_const t), integral_mul_const, integral_mul_const,
    bit_integral ha, hfA, hp.2.2] at hmono
  exact ⟨A, ha, hfA, by linarith only [hmono]⟩

def costBase (D : Finset Reading) (u : Reading → Trial) (x : T) : ℝ :=
  ∑ r ∈ D, (u r).cost 1 x

def costDiff (D : Finset Reading) (u : Reading → Trial) (x : T) : ℝ :=
  ∑ r ∈ D, ((u r).cost r.1 x - (u r).cost 1 x)

def totalCost (D : Finset Reading) (u : Reading → Trial) (w : T → ℝ) : ℝ :=
  ∑ r ∈ D, ∫ x : T, (1 - w x) * (u r).cost 1 x + w x * (u r).cost r.1 x

theorem trial_cont (u : Trial) (c : ℂ) : Continuous (u.cost c) := by
  unfold Trial.cost
  exact continuous_finsetSum _ fun i _ =>
    (((u.J i).continuous.sub (continuous_const.mul (u.E i).continuous)).norm.pow 2)

theorem diff_cont (D : Finset Reading) (u : Reading → Trial) :
    Continuous (costDiff D u) :=
  continuous_finsetSum _ fun _ _ => (trial_cont _ _).sub (trial_cont _ _)

def Weight (w : T → ℝ) : Prop :=
  ∀ g : T → ℝ, Continuous g → Integrable (fun x => w x * g x)

theorem weight_bit {A : Set T} (ha : MeasurableSet A) : Weight (bit A) :=
  fun _ hg => bit_mul_integrable ha (continuous_int hg)

theorem weight_real (p : C(T, ℂ)) : Weight (fun x => (p x).re) :=
  fun _ hg => continuous_int ((Complex.continuous_re.comp p.continuous).mul hg)

theorem totalCost_eq (D : Finset Reading) (u : Reading → Trial) {w : T → ℝ} (hw : Weight w) :
    totalCost D u w = (∫ x : T, costBase D u x) + ∫ x : T, w x * costDiff D u x := by
  have hi (r : Reading) : Integrable (fun x =>
      (1 - w x) * (u r).cost 1 x + w x * (u r).cost r.1 x) := by
    simp_rw [sub_mul, one_mul]
    exact ((continuous_int (trial_cont _ _)).sub (hw _ (trial_cont _ _))).add (hw _ (trial_cont _ _))
  have hb : Continuous (costBase D u) := continuous_finsetSum _ fun _ _ => trial_cont _ _
  rw [totalCost, ← integral_finsetSum _ (fun r _ => hi r),
    ← integral_add (continuous_int hb) (hw _ (diff_cont _ _))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [costBase, costDiff, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => by ring)

/-- A single binary geometry with no increase in the sum of all errors. -/
theorem round_all (D : Finset Reading) (u : Reading → Trial)
    {f : ℝ} (hf : f ∈ Icc 0 1) {p : C(T, ℂ)} (hp : Mask f p) :
    ∃ A : Set T, MeasurableSet A ∧ volume.real A = f ∧
      totalCost D u (bit A) ≤ totalCost D u (fun x => (p x).re) := by
  obtain ⟨A,ha,hfA,hle⟩ := round_weight _ (diff_cont D u) hf hp
  refine ⟨A,ha,hfA,?_⟩
  rw [totalCost_eq D u (weight_bit ha), totalCost_eq D u (weight_real p)]
  exact add_le_add le_rfl hle

end Milton.P3
