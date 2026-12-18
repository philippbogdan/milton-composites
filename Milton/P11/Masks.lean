import Milton.Common.SmoothCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Reserve a compact part of an interval avoiding all rational numbers.
Its complement in the interval can be arbitrarily small. Smooth masks
equal one on the reserved set and eventually vanish at every other point.
-/
noncomputable section
namespace Milton.P11
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

theorem compact_mask (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ) :
    ∃ (S : Set ℝ) (p : ℕ → ℝ → ℝ), IsCompact S ∧
      (∀ q : ℚ, (q:ℝ) ∉ S) ∧
      (∀ j, ContDiff ℝ ∞ (p j)) ∧
      (∀ j t, p j t ∈ Icc (0:ℝ) 1) ∧
      (∀ j t, t ∉ Ioo a b → p j t = 0) ∧
      (∀ j, (∫ t in a..b, 1 - p j t) ≤ δ) ∧
      (∀ t, t ∉ S → ∀ᶠ j in atTop, p j t = 0) := by
  let D := insert a (insert b (range fun q : ℚ => (q:ℝ)))
  have hD : D.Countable := ((countable_range _).insert b).insert a
  obtain ⟨U,hDU,hU,hμ⟩ := exists_isOpen_lt_of_lt (μ := volume) D (ENNReal.ofReal δ)
    (by rw [hD.measure_zero]; exact ENNReal.ofReal_pos.mpr hδ)
  let S := Icc a b \ U
  have hS : IsCompact S := isCompact_Icc.diff hU
  have hs : S ⊆ Ioo a b := by
    rintro x ⟨⟨ha,hb⟩,hx⟩
    exact ⟨ha.lt_of_ne (fun he => hx (he ▸ hDU (by simp [D] : a ∈ D))),
      hb.lt_of_ne (fun he => hx (he.symm ▸ hDU (by simp [D] : b ∈ D)))⟩
  let V (j : ℕ) := Ioo a b ∩ thickening (1 / ((j:ℝ)+1)) S
  have hV (j : ℕ) : IsOpen (V j) := isOpen_Ioo.inter isOpen_thickening
  have hsV (j : ℕ) : S ⊆ V j := by
    intro x hx
    exact ⟨hs hx,mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; positivity⟩⟩
  choose p hp _ hpc hbound hone using fun j => smooth_cutoff hS (hV j) (hsV j)
  have hpz (j : ℕ) (x : ℝ) (hx : x ∉ V j) : p j x = 0 :=
    Function.support_subset_iff'.mp ((subset_tsupport _).trans (hpc j)) x hx
  refine ⟨S,p,hS,?_,hp,hbound,?_,?_,?_⟩
  · intro q hq
    exact hq.2 (hDU (by simp [D]))
  · intro j t ht
    exact hpz j t (fun h => ht h.1)
  · intro j
    have hfin : volume U ≠ ⊤ := (hμ.trans_le le_top).ne
    have hreal : volume.real U ≤ δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ.le).trans_eq (ENNReal.toReal_ofReal hδ.le)
    have hI : IntegrableOn (fun t => 1 - p j t) (Ioc a b) volume :=
      (continuous_const.sub (hp j).continuous).integrableOn_Ioc
    have hJ : IntegrableOn (U.indicator (fun _ => (1:ℝ))) (Ioc a b) volume :=
      (continuous_const.integrableOn_Ioc (a := a) (b := b)).indicator hU.measurableSet
    rw [intervalIntegral.integral_of_le hab.le]
    refine (setIntegral_mono_on hI hJ measurableSet_Ioc ?_).trans ?_
    · intro x hx
      by_cases h : x ∈ U
      · simp [h, (hbound j x).1]
      · have he : p j x = 1 := (hone j x ⟨⟨hx.1.le,hx.2⟩,h⟩).eq_of_nhds
        simp [h,he]
    · rw [setIntegral_indicator hU.measurableSet, setIntegral_const]
      simp only [smul_eq_mul, mul_one]
      exact (measureReal_mono inter_subset_right hfin).trans hreal
  · intro x hx
    obtain ⟨r,hr,hrx⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl x hx
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hr)] with j hj
    apply hpz j x
    intro hv
    obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hv.2
    exact (hrx (show z ∈ ball x r from by rw [mem_ball,dist_comm]; exact hz'.trans hj)) hz

end Milton.P11
